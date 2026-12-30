import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Defs
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.DistributiveLattice
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Asymptotics Finset Filling
open SteinbergRankThree (Bop)
open Divisor (std deg volume)
variable [SteinbergRankThree.Datum] {n : ℕ} {D D' E : Divisor n}

def walls : (Fin 2 × Fin n → ℝ) →ₗ[ℝ] Divisor n := ∑ w : Fin 2 × Fin n, Finsupp.lsingle (Wall.coord w.1 w.2) ∘ₗ .proj w

theorem walls_apply (e : Fin 2 × Fin n → ℝ) : walls e = ∑ k, ∑ i, .single (.coord k i) (e (k, i)) := by
  simp only [walls, LinearMap.sum_apply, Fintype.sum_prod_type]; rfl
theorem walls_mono : Monotone (walls (n := n)) := fun _ _ h => by simp only [walls_apply]; gcongr; exact h _
theorem deg_walls (e : Fin 2 × Fin n → ℝ) (k) : deg (walls e) k = ∑ i, e (k, i) := by fin_cases k <;> simp [walls_apply]
@[simp] theorem walls_single (k) (i : Fin n) (r) : walls (Pi.single (k, i) r) = .single (.coord k i) r := by
  rw [walls, LinearMap.sum_apply, Fintype.sum_eq_single (k, i) fun _ h => by simp [h]]; simp

def chart (i : Fin 2 → Fin n) : Set (Fin 2 × Fin n) := {w | w.2 = i w.1}

theorem walls_chart (i : Fin 2 → Fin n) (e) : walls ((chart i).indicator e) = .corner (fun k => e (k, i k)) i :=
  (walls_apply _).trans (sum_congr rfl fun k _ => (Fintype.sum_eq_single (i k) fun _ h => by simp [chart, h]).trans (by simp [chart]))

section
variable {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) {a : Y.Pt → Bop K}

variable (E D) in
def secs : K.Sub (Fin (Y.dim E)) := (Y.gauss.jet D E).range

theorem rk_jet (le : deg D ≤ deg E) {X} (l : X ≤ Y.frame D) : rk ((Y.gauss.jet D E).image X) = rk X := by
  have z : X ⊓ (Y.gauss.jet D E).ker = ⊥ := (sub_le_ball_iff (t := 0)).1 <| sub_within_iff.1 <| LE.le.trans_within (by
    rw [← Y.gauss.into le, GaussianFoundations.Hom.map_inf]
    exact inf_le_inf (sub.mono l) ((preact_sub ..).ge.trans (preact_mono _ (by simp)))) (Y.gauss.bounded D)
  simpa only [z, rk_bot, add_zero] using Lifting.rk_image_add (Y.gauss.jet D E) X

theorem rk_frameSections (le : deg D ≤ deg E) : rk (secs D E Y) = Y.unit * volume D := by
  rw [secs, ← Y.gauss.image_jet, rk_jet Y le le_rfl, Y.rk_frame]

variable {Y} in
theorem jet_range (p : Y.Acts D D' a) : (Y.gauss.jet D' E).image (Y.act D D' a).range = (Y.gauss.onJets E a).image (secs D E Y) := by
  simpa only [Lin.Map.image_comp] using! congr(($(Y.gauss.jet_act E p.mem p.off)).image ⊤)

variable {Y} in
theorem image_sections₂ (p : Y.Acts D D' a) : (Y.gauss.onJets E a).image (secs D E Y) ≤ secs D' E Y := jet_range p ▸ Lin.Map.image_mono _ le_top

theorem jet_part (le : D ≤ D') : (Y.gauss.jet D' E).image (Y.act D D' 1).range = secs D E Y := by
  simpa only [Lin.Map.image_comp] using! congr(($(Y.gauss.jet_one le E)).image ⊤)

theorem sections_mono₃ (le : D ≤ D') : secs D E Y ≤ secs D' E Y := jet_part Y le ▸ Lin.Map.image_mono _ le_top

omit [SteinbergRankThree.Datum] in
theorem image_finsetSup {L : Lin} {α : Type*} {ι κ : Type} [Finite ι] [Finite κ] (f : L.Map ι κ) (s : Finset α) (X) : f.image (s.sup X) = s.sup fun a => f.image (X a) :=
  apply_sup_eq_sup_comp f.image (fun _ _ => Lin.Map.image_sup ..) f.image_bot

theorem frameSections_le_sup_coord (k) {e : Fin n → ℝ} (p : 0 ≤ e) (le : ∑ i, e i ≤ deg D k) : secs D E Y ≤ univ.sup fun i => secs (D - .single (.coord k i) (e i)) E Y := by
  rw [secs, ← Y.gauss.image_jet, Y.graded.frame_eq (k := k) (fun _ => rfl) p le, image_finsetSup]
  exact sup_mono_fun fun i _ => (jet_part Y (by simpa using p i)).le

theorem frameSections_le_sup_charts {e : Fin 2 × Fin n → ℝ} (p : 0 ≤ e) (le : deg (walls e) ≤ deg D) : secs D E Y ≤ univ.sup fun i => secs (D - walls ((chart i).indicator e)) E Y :=
  (frameSections_le_sup_coord Y 0 (fun i => p (0, i)) (deg_walls e 0 ▸ le 0)).trans <| Finset.sup_le fun i _ => (frameSections_le_sup_coord Y 1 (e := fun i => e (1, i)) (fun i => p (1, i)) (by simpa [deg_walls] using le 1)).trans <|
    Finset.sup_le fun j _ => le_sup_of_le (mem_univ ![i, j]) (by simp [walls_chart, Divisor.corner, sub_sub])

theorem frameSections_sup_inf_le {s : Finset (Fin 2 × Fin n → ℝ)} {e g} (le : deg (D - walls g) ≤ deg E) (p : ∀ f ∈ s, g ≤ f) (q : g ≤ e) :
    (s.sup fun f => secs (D - walls f) E Y) ⊓ secs (D - walls e) E Y ≤ s.sup fun f => secs (D - walls (f ⊔ e)) E Y := by
  classical
  let ν (f : Fin 2 × Fin n → ℝ) (k i) := (f (k, i) - g (k, i)).toNNReal
  let P (f) := Y.part (D - walls g) (.mono Wall.coord (ν f))
  have mono {f} (h : g ≤ f) : Divisor.mono Wall.coord (ν f) = walls (f - g) := by
    simp only [walls_apply, Divisor.mono, ν, Real.coe_toNNReal _ (sub_nonneg.2 (h _)), Pi.sub_apply]
  have eq {f} (h : g ≤ f) : secs (D - walls f) E Y = (Y.gauss.jet _ E).image (P f) := by
    rw [← jet_part Y (sub_le_sub_left (walls_mono h) D), ← Y.part_eq (E := .mono Wall.coord (ν f)) (by simp [mono h])]
  have sub {f} (h : g ≤ f) : P f ≤ Y.frame _ := Y.part_le _ (by simpa [mono h] using walls_mono h)
  have d : s.sup P ⊓ P e = s.sup fun f => P (f ⊔ e) := by
    have k (f) : ν (f ⊔ e) = ν f ⊔ ν e := funext₂ fun _ _ => by simp [ν, ← max_sub_sub_right, Real.toNNReal_monotone.map_max]
    simpa only [P, sup_image, Function.comp_def, k] using Y.graded.distrib (D - walls g) (s.image ν) (ν e)
  rw [sup_congr rfl fun f m => eq (p f m), eq q, sup_congr (s₁ := s) rfl fun f _ => eq (f := f ⊔ e) (q.trans le_sup_right), ← image_finsetSup, ← image_finsetSup, ← d]
  refine (eq_of_le_of_rk_le (le_inf (Lin.Map.image_mono _ inf_le_left) (Lin.Map.image_mono _ inf_le_right)) ?_).ge
  have a := Finset.sup_le fun f m => sub (p f m)
  have := excess_eq_rank_sub_rank_inf₂ ((Y.gauss.jet _ E).image (s.sup P)) ((Y.gauss.jet _ E).image (P e))
  rw [exc, ← Lin.Map.image_sup, rk_jet Y le a, rk_jet Y le (sub q), rk_jet Y le (sup_le a (sub q)), ← exc, excess_eq_rank_sub_rank_inf₂] at this
  rw [rk_jet Y le (inf_le_left.trans a)]; linarith
end

variable {Λ : Type} {l : Filter Λ} {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] {Y : ∀ j, Fibre n (K j)} {A A' B B' C : ∀ j, (Y j).Pt → (K j).Sub Unit}
  {M N : ∀ j, (K j).Sub (Fin ((Y j).dim E))} {a u : ∀ j, (Y j).Pt → Bop (K j)} {ε : Λ → ℝ}

variable (l) in
def Under (A B : ∀ j, (Y j).Pt → (K j).Sub Unit) : Prop := Tendsto (fun j => (Y j).gauss.mean fun y => exc (A j y) (B j y)) l (𝓝 0)

namespace Under
theorem of_mean (t : Tendsto ε l (𝓝 0)) (h : ∀ j, ((Y j).gauss.mean fun y => exc (A j y) (B j y)) ≤ ε j) : Under l A B :=
  squeeze_zero (fun _ => Weight.nonneg _ fun _ => exc_nonneg ..) h t
theorem of_dist (t : Tendsto ε l (𝓝 0)) (h : ∀ j, ((Y j).gauss.mean fun y => dist (A j y) (B j y)) ≤ ε j) : Under l A B ∧ Under l B A :=
  ⟨.of_mean t fun j => (Weight.mono _ fun _ => excess_le_dist₂ ..).trans (h j), .of_mean t fun j => (Weight.mono _ fun _ => (excess_le_dist₂ ..).trans (dist_comm ..).le).trans (h j)⟩
theorem of_le (h : A ≤ B) : Under l A B := .of_mean tendsto_const_nhds fun j => by simp [excess_eq_zero₂.2 (h j _)]
theorem under_of_excess_le_add {C' : ∀ j, (Y j).Pt → (K j).Sub Unit} (h : Under l A B) (k : Under l A' B') (le : ∀ j y, exc (C j y) (C' j y) ≤ exc (A j y) (B j y) + exc (A' j y) (B' j y)) :
    Under l C C' := .of_mean (add_zero (0 : ℝ) ▸ h.add k) fun j => (Weight.mono _ (le j)).trans (Weight.map_add ..).le
protected theorem trans (h : Under l A B) (k : Under l B C) : Under l A C := h.under_of_excess_le_add k fun _ _ => excess_triangle₄ ..
protected theorem sup (h : Under l A B) (k : Under l A' B') : Under l (A ⊔ A') (B ⊔ B') := h.under_of_excess_le_add k fun _ _ => excess_sup_sup ..
theorem image (h : Under l A B) (a : ∀ j, (Y j).Pt → Bop (K j)) : Under l (fun j y => (Bop.val (a j y)).image (A j y)) fun j y => (Bop.val (a j y)).image (B j y) :=
  .of_mean h fun _ => Weight.mono _ fun _ => Lin.Map.excess_image_le₄ ..
theorem preimage (h : Under l A B) (a : ∀ j, (Y j).Pt → Bop (K j)) : Under l (fun j y => (Bop.val (a j y)).preimage (A j y)) fun j y => (Bop.val (a j y)).preimage (B j y) :=
  .of_mean h fun _ => Weight.mono _ fun _ => Lin.Map.excess_preimage_le₄ ..
end Under

variable (l) in
def Follows (A : ∀ j, (Y j).Pt → (K j).Sub Unit) (M : ∀ j, (K j).Sub (Fin ((Y j).dim E))) : Prop :=
  ∃ B, Under l A B ∧ Under l B A ∧ ∀ j, (Y j).gauss.Reads E (fun y => sub (B j y)) (sub (M j))

variable (E) in
abbrev ops (a : ∀ j, (Y j).Pt → Bop (K j)) (j) := (Y j).gauss.onJets E (a j)
def pre (a : ∀ j, (Y j).Pt → Bop (K j)) (M : ∀ j, (K j).Sub (Fin ((Y j).dim E))) (j) := (Y j).gauss.jets E ⊓ (ops E a j).preimage (M j)

namespace Follows
theorem congr (h : Follows l A M) (a : Under l B A) (b : Under l A B) : Follows l B M := h.imp fun _ h => ⟨a.trans h.1, h.2.1.trans b, h.2.2⟩
theorem top : Follows (Y := Y) l ⊤ fun j => (Y j).gauss.jets E := ⟨⊤, .of_le le_rfl, .of_le le_rfl, fun _ => by simpa only [Pi.top_apply, Lax.map_top] using .top⟩
theorem bot : Follows (Y := Y) (E := E) l ⊥ ⊥ := ⟨⊥, .of_le le_rfl, .of_le le_rfl, fun _ => by simpa using .bot⟩
protected theorem sup : Follows l A M → Follows l B N → Follows l (A ⊔ B) (M ⊔ N) :=
  fun ⟨_, a, b, r⟩ ⟨_, c, d, s⟩ => ⟨_, a.sup c, b.sup d, fun j => by simpa using (r j).sup (s j)⟩
theorem finsetSup {ι : Type} {A : ι → ∀ j, (Y j).Pt → (K j).Sub Unit} {M : ι → ∀ j, (K j).Sub (Fin ((Y j).dim E))} (h : ∀ o, Follows l (A o) (M o)) (s : Finset ι) :
    Follows l (s.sup A) (s.sup M) := s.cons_induction_on bot fun o _ _ k => by simpa only [sup_cons] using (h o).sup k
theorem image (m : ∀ j, a j ∈ (Y j).ringOff (Y j).sites) : Follows l A M → Follows l (fun j y => (Bop.val (a j y)).image (A j y)) (img (ops E a) M) :=
  fun ⟨_, p, q, r⟩ => ⟨_, p.image a, q.image a, fun j => by simpa only [act_sub] using! (r j).act (m j).1.choose_spec (m j).2⟩
theorem preimage (m : ∀ j, a j ∈ (Y j).ringOff (Y j).sites) : Follows l A M → Follows l (fun j y => (Bop.val (a j y)).preimage (A j y)) (pre a M) :=
  fun ⟨_, p, q, r⟩ => ⟨_, p.preimage a, q.preimage a, fun j => by simpa only [pre, preact_sub, GaussianFoundations.Hom.map_inf] using (r j).preact (m j).1.choose_spec (m j).2⟩

theorem below (le : Under l A B) : Follows l A M → Follows l B N → Below l (fun j => (Y j).unit) M N := by
  rintro ⟨A', -, p, r⟩ ⟨B', q, -, s⟩
  refine Fibre.isLittleO_unit.2 ((mul_zero (volume E) ▸ Tendsto.const_mul (volume E) (p.trans (le.trans q))).congr fun j => ?_)
  have a := ((r j).sup (s j)).rk_eq
  have b := (s j).rk_eq
  simp only [← GaussianFoundations.Hom.map_sup, span_sub, Frames.rk_frame] at a b
  simp only [exc, a, b, Weight.map_sub]
  field_simp [(Y j).unit_pos.ne']
end Follows
end SteinbergForms.Sections
