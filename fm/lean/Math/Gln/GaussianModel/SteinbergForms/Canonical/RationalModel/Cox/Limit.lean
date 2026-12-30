import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.Ring
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.CommonMarkedRing
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FrameAbsorption

namespace SteinbergForms.Canonical.Model.Ultra

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Filling Lifting
open SteinbergRankThree (Bop)
open SteinbergForms.Canonical.Model.Const (constant)
open Filling.Divisor (hodge)
open Cover.Lengths (Reads value sections)
open Maass.Reduction.ValuationRanks.Valuations (diag)

noncomputable section

variable [SteinbergRankThree.Datum] {n q : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Z : Y.Pt → Bool} {S : Set Site} {𝒰 : Ultrafilter ℕ}
  [Unbounded (𝒰 : Filter ℕ)] {V : ValuedPow 𝒰 1 K} {v : SteinbergRankThree.Limit.Scaled V} {D E : Filling.Divisor n} {α β : Type} [Finite α] [Finite β]

set_option linter.unusedSectionVars false

theorem onMap_diag {a : K.Map α β} {b} (h : Tends V (fun _ => a) b) : (V.diag one_pos).onMap a = b := Lin.Map.graph_injective ((Hom.map_graph ..).symm.trans h.lim)

theorem image_diag_le (v : SteinbergRankThree.Limit.Scaled V) {a : ℕ → K.Map α α} {b} (h : Tends V a b) {X} (k : ∀ i, (a i).image X ≤ X) : b.image (V.diag one_pos X) ≤ V.diag one_pos X := by
  obtain ⟨e, mem, fix, int⟩ := exists_proj_act (ball 0) X
  obtain ⟨_, t⟩ := Limit.exists_limit v (a := fun _ => e) fun _ => int.trans_le inf_le_left
  obtain rfl := onMap_diag t
  have z := (h.comp t).unique (t.comp (h.comp t)) (.of_forall fun i => DFunLike.ext _ _ fun x => (fix _ (k i (Lin.Map.mem_image.2 ⟨_, mem x, rfl⟩))).symm)
  obtain rfl : e.image ⊤ = X := le_antisymm (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (mem x)) fun x m => Lin.Map.mem_image.2 ⟨x, trivial, fix x m⟩
  rw [Hom.map_image, ← Lin.Map.image_comp, z, Lin.Map.image_comp]
  exact Lin.Map.image_mono _ (by simp)

theorem height_standard (w) : Y.gauss.height (.std n w) = 0 := by simp [Divisor.std_apply, ← Finsupp.smul_single_one _ (w _), -Finsupp.smul_single, Y.gauss_height]

theorem height_gap (D : Poles n) : Y.gauss.height D.gap = 0 ∧ Y.gauss.height (-D.gap) = 0 := by simpa using Y.height_gap 0 D

section

variable (L : (constant Y v).Limit)

theorem exists_diagonal {B : Type} [Ring B] (φ : B →+* Y.Germ) (h : ∀ s, φ s ∈ Y.germs S) : ∃ ψ : B →+* L.Germ, ∀ s, ψ s ∈ L.germs S ∧ L.Lim (fun _ => φ s) (ψ s) := by
  obtain ⟨ψ, k⟩ := L.exists_hom S
  refine ⟨ψ.comp (((Pi.constRingHom _ _).comp φ).codRestrict _ fun s => ?_), fun _ => k _⟩
  obtain ⟨a, ⟨⟨D, m⟩, o⟩, e⟩ := h s
  obtain ⟨t, l⟩ := Y.gauss.exists_vanishes m
  obtain ⟨f, m, o, g⟩ := L.exists_form (D := D) (t := t - Y.gauss.height D) (a := fun _ => a) ⟨⟨_, fun _ => ⟨le_rfl, m⟩, tendsto_const_nhds⟩,
    fun _ => l.ae.mono fun _ l => Bop.deep_iff.2 (by simpa using l)⟩ fun _ => o
  exact ⟨f, ⟨f, ⟨⟨D, m⟩, o⟩, rfl⟩, _, f, funext fun _ => e, rfl, g⟩

variable {L} {a : Y.Germ} {f : L.Germ}

theorem lim_sec (h : L.Lim (fun _ => a) f) (z : Y.gauss.height D = 0) (m : a ∈ Y.sec S D) : f ∈ L.sec S D :=
  let ⟨_, m, k⟩ := L.exists_lim (fun _ => z) fun _ => m; k.unique h ▸ m

theorem lim_low (h : L.Lim (fun _ => a) f) {p t} (l : Y.Low (if Z · = p then t else 0) a) : L.Low (if L.side (fun _ => Z) · = p then t else 0) f := h.low (by simpa using l)

theorem lim_power₂ {t} (h : L.Lim (fun _ => a) f) (e : a = (pw t : Y.Pt → Bop K)) : f = (pw t : L.Pt → Bop V.K) :=
  h.unique ⟨fun _ => pw t, _, e ▸ rfl, rfl, .of_forall fun _ => by simpa using Goes.power v t⟩

theorem lim_unit (h : L.Lim (fun _ => a) f) {D : Poles n} : (∃ u : Y.Germˣ, u = a ∧ u.1 ∈ Y.sec S D.gap ∧ u⁻¹.1 ∈ Y.sec S (-D.gap)) →
    ∃ u : L.Germˣ, u = f ∧ u.1 ∈ L.sec S D.gap ∧ u⁻¹.1 ∈ L.sec S (-D.gap) := by
  rintro ⟨u, rfl, x, y⟩
  obtain ⟨g, m, k⟩ := L.exists_lim (fun _ => (height_gap D).2) fun _ => y
  have one : L.Lim (fun _ => 1) 1 := .one
  exact ⟨⟨f, g, (h.mul k).unique (by simpa [Pi.mul_def] using one), (k.mul h).unique (by simpa [Pi.mul_def] using one)⟩, rfl, lim_sec h (height_gap D).1 x, m⟩

variable (L)

theorem hasScheme (h : Y.HasScheme Z q) : L.HasScheme (L.side fun _ => Z) q := fun S c =>
  let ⟨C⟩ := h S c; let ⟨ψ, k⟩ := exists_diagonal L C.φ C.germ
  ⟨C.scheme, C.cut, ψ, _, C.pos, (k · |>.1), lim_power₂ (k _).2 C.scalar, fun m => (C.mem m).imp (lim_sec (k _).2 (height_standard _)) (lim_low (k _).2), fun e => lim_unit (k _).2 (C.unit e)⟩

theorem sites_limit : L.sites = Y.sites := L.sites_eq.trans (Set.iUnion_const (ι := ℕ) Y.sites)

theorem image_value {A B} (r : Reads Y A (B : K.Sub Unit)) (c : S.Countable) (le : Y.sites ⊆ S) (on : ∀ y, On S (A y)) {f} (i : L.Integral D f) (o : Off S f) :
    (Bop.val (L.gauss.value f)).image (V.diag one_pos B) ≤ V.diag one_pos B := by
  have l := (sites_limit L).trans_subset le
  have keeps {D a g} (k : (constant Y v).Regular D 0 a) (o : ∀ i, Off S (a i)) (m : g ∈ L.forms D) (p : Off S g) (h) :=
    image_diag_le v (L.goes_value k (o · |>.mono l) m (p.mono l) h) (X := B) fun i => Lin.Map.image_le_iff.2 fun x m => by
      simpa using r.stable (m := Unit) ⟨k.ring i, (o i).mono le⟩ (fun y => (On.indep_compl (on y) (o i y)).symm) (Lin.Map.mem_image.2 ⟨x, by simpa using m, rfl⟩)
  obtain ⟨u, p, unit, ou, rp, op, gp, h⟩ := L.fraction c fun _ : Unit => ⟨i, o⟩
  obtain ⟨q, rq, oq, gq⟩ := h ()
  have full := (L.gauss.rank_value unit.mem (ou.mono l)).trans (L.gauss.mean.congr_ae (g := fun _ => (1 : Bop V.K).rank)
    ((unit.unit.filter_mono L.gauss.ae_le).mono fun _ e => Bop.rank_eq_of_lattice (by simpa using e)))
  have inj : (Bop.val (L.gauss.value u)).ker = ⊥ := by
    replace full : rk ((Bop.val (L.gauss.value u)).image ⊤) = 1 := by simpa using! full
    simpa [full] using rk_image_add (Bop.val (L.gauss.value u)) ⊤
  nth_rw 1 [← eq_of_le_of_rk_le (keeps rp op unit.mem ou gp) (by simpa [inj] using (rk_image_add (Bop.val (L.gauss.value u)) (V.diag one_pos B)).ge), ← Lin.Map.image_comp]
  simpa only [L.gauss.value_mul i.mem unit.mem (o.mono l) (ou.mono l)] using! keeps rq oq (L.mul_mem' i.mem unit.mem) (o.mul ou) gq

abbrev within (Y : Fibre n K) (B : K.Sub Unit) (D) := Y.frame D ⊓ ⨅ F, (Y.gauss.jet D F).preimage (B.pow _)

theorem image_within {B f} (h : Y.Acts D E f) (l : (Bop.val (Y.gauss.value f)).image B ≤ B) : (Y.act D E f).image (within Y B D) ≤ within Y B E := by
  refine le_inf (h.image_le _) (le_iInf fun F => Lin.Map.image_le_iff.2 (inf_le_of_right_le (iInf_le_of_le F fun x m => ?_)))
  simp only [Lin.Map.mem_preimage, ← Lin.Map.comp_apply, Y.gauss.jet_act F h.mem h.off, Lin.Sub.mem_pow] at m ⊢
  exact fun k => by simpa [Maass.Reduction.ValuationRanks.Valuations.diag_apply] using! l (Lin.Map.mem_image.2 ⟨_, m k, rfl⟩)

theorem tends_germ (h : L.Lim (fun _ => a) f) (z : Y.gauss.height (E - D) = 0) (m : a ∈ Y.sec Y.sites (E - D)) :
    Tends V (fun i => (L.dim_eq i ▸ ((constant Y v).Y i).actGerm D E a : K.Map (Fin (L.dim D)) (Fin (L.dim E)))) (L.actGerm D E f) := by
  obtain ⟨a, i, o, rfl⟩ := m
  have int := (Fibre.integral_iff.2 i).vanishes
  have off := o.mono (sites_limit L).le
  obtain ⟨g, m, p, k⟩ := L.exists_form (t := 0) (a := fun _ => a) ⟨⟨_, fun _ => ⟨le_rfl, int.mem⟩, tendsto_const_nhds⟩,
    fun _ => int.ae.mono fun _ l => Bop.deep_iff.2 (by rw [z] at l; simpa using l)⟩ fun _ => off
  obtain rfl := h.unique ⟨fun _ => a, g, rfl, rfl, k⟩
  simp only [L.actGerm_coe ⟨m, p⟩, Y.actGerm_coe ⟨i.mem, o⟩]
  exact L.tends_act (t := 0) (a := fun _ => a) (fun _ => z) (fun _ => ⟨by simpa using int, off⟩) ⟨m, p⟩ (L.gauss.ae_le k)

theorem exists_action (G : Gauge Y Z S) (e : G.φ G.parts.ϖ = (pw G.δ : Y.Pt → Bop K)) : ∃ H : Gauge.Action L.toFibre (L.side fun _ => Z) S G.A G.parts,
    H.φ G.parts.ϖ = (pw H.δ : L.Pt → Bop V.K) ∧ ∀ s, L.Lim (fun _ => G.φ s) (H.φ s) := by
  obtain ⟨ψ, k⟩ := exists_diagonal L G.φ G.germ
  have power := lim_power₂ (k G.parts.ϖ).2 e
  have le := (sites_limit L).trans_subset G.le
  refine ⟨⟨le, ψ, fun s => (k s).1, fun {a s} m => ?_, fun a i => ?_, G.δ, G.pos, ?_, fun {_ _ s} m => ?_⟩, ?_, ?_⟩
  · exact lim_sec (k s).2 (by rw [hodge, height_standard]) (G.mem m)
  · exact lim_unit (k _).2 (G.unit a i)
  · exact ⟨Bop.power V.K G.δ, by simp, power, fun _ _ _ => (Bop.on_power ∅ G.δ).act_diag_le (by simp) (Bop.norm_power G.δ).le⟩
  · exact lim_low (k s).2 (G.low m)
  · exact power
  · exact fun s => (k s).2

end

variable (Y v) in
abbrev ultra := (constant Y v).limit

theorem frame_ultra (D) : (ultra Y v).frame D = V.diag one_pos (Y.frame D) := by
  have := onMap_diag (a := Y.act D D 1) ((ultra Y v).tends_act (D := D) (E := D) (t := 0) (a := 1) (by simp)
    (fun _ => ⟨by simpa using Y.gauss.vanishes_one le_rfl, .one⟩) (.one le_rfl) (.of_forall fun _ => Goes.one))
  exact (congrArg Lin.Map.range this.symm).trans (by simp; rfl)

theorem sections_ultra (z : Y.gauss.height D = 0) (A) : V.diag one_pos (sections Y D A) = within (ultra Y v).toFibre (V.diag one_pos (value Y A)) D := by
  rw [sections, Hom.map_inf, (V.diag one_pos).toEmb.map_iInf]
  refine congrArg₂ _ (frame_ultra D).symm (iInf_congr fun F => .trans ?_ (congrArg (Lin.Map.preimage · _)
    (onMap_diag (a := (scalarMap 0).comp (Y.gauss.jet D F)) ((ultra Y v).tends_jet F fun _ => z))))
  have (X : K.Sub (Fin (Y.dim F))) : (Y.gauss.jet D F).preimage X = ((scalarMap 0).comp (Y.gauss.jet D F)).preimage X := by
    nth_rw 2 [← show (scalarMap 0).image X = X by simpa [-act_scalarMap] using congr(span $(act_scalarMap 0 (sub X)))]
    ext; simp only [Lin.Map.mem_preimage, Lin.Map.mem_image, Lin.Map.comp_apply, (scalarMap_bijective 0).1.eq_iff, exists_eq_right]
  rw [this]; exact (Hom.map_preimage ..).trans (congrArg (Lin.Map.preimage _) (by simp; rfl))

theorem image_sections {A} (r : Reads Y A (value Y A)) (c : S.Countable) (le : Y.sites ⊆ S) (on : ∀ y, On S (A y)) (d : Y.gauss.height D = 0) (e : Y.gauss.height E = 0) {f}
    (i : (ultra Y v).Integral (E - D) f) (o : Off S f) : ((ultra Y v).act D E f).image (V.diag one_pos (sections Y D A)) ≤ V.diag one_pos (sections Y E A) :=
  (Lin.Map.image_mono _ (sections_ultra (v := v) d A).le).trans ((image_within ⟨i.mem, o.mono ((sites_limit _).trans_subset le)⟩ (image_value _ r c le on i o)).trans
    (sections_ultra (v := v) e A).ge)

theorem act_ultra {a f} (h : (ultra Y v).Lim (fun _ => a) f) (z : Y.gauss.height (E - D) = 0) (m : a ∈ Y.sec Y.sites (E - D)) :
    (V.diag one_pos).onMap (Y.actGerm D E a) = (ultra Y v).actGerm D E f := onMap_diag (tends_germ _ h z m)

end

end SteinbergForms.Canonical.Model.Ultra
