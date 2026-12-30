import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.Heights
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GradedGenerators
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SmithForm

noncomputable section

namespace SteinbergForms.Cover.Flags
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) (v : Y.Vertex)
  {k : Fin 2} {s t ε δ : ℝ} {b b' : SL(n, ℚ_[ℓ])} {r r' : Fin 2 → Fin n → ℝ} {D E F : Divisor n} {N : K.Mod (Fin (Y.dim D))}

def quot (E : Divisor n) (X : K.Mod (Fin (Y.dim D))) := sub (Y.frame (D - E)) ⊓ (Y.act (D - E) D 1).submodulePreimage X

theorem act_quot (h : 0 ≤ E) (X) : (Y.act (D - E) D 1).act (quot E X) = sub (Y.part D E) ⊓ X := by
  rw [quot, act_inf_preact, act_sub, (Frames.Acts.one (sub_le_self _ h)).image_frame]; rfl

theorem quot_lattice (h : 0 ≤ E) (c) : quot E (twist c (v.lattice D)) = twist (c - v.height E) (v.lattice (D - E)) := by
  simpa [quot, ← sub_eq_add_neg] using congr(twist c $(v.preact_one (sub_le_self D h)))

theorem quot_le (h : 0 ≤ E) (l : N ≤ twist t (v.lattice D)) : quot E N ≤ twist (t - v.height E) (v.lattice (D - E)) := by
  rw [← quot_lattice v h]; unfold quot; gcongr

theorem lattice_inf_part (h : 0 ≤ E) : v.lattice D ⊓ sub (Y.part D E) = twist (-v.height E) ((Y.act (D - E) D 1).act (v.lattice (D - E))) := by
  rw [← act_twist, ← zero_sub, ← quot_lattice v h, act_quot h, twist_zero, inf_comm]

theorem image_part_le (h : 0 ≤ E) (k : 0 ≤ F) : (Y.act (D - E) D 1).image (Y.part (D - E) F) ≤ Y.part D F := by
  have e {A B C : Divisor n} (p : A ≤ B) (q : B ≤ C) : (Y.act B C 1).image (Y.act A B 1).range = (Y.act A C 1).range := by
    have := (Frames.Acts.one (Y := Y.toFrames) q).act_mul (.one p)
    rw [one_mul] at this
    ext; simp [this]
  rw [Frames.part, e (sub_le_self _ k) (sub_le_self _ h), ← e (sub_le_sub_right (sub_le_self _ h) F) (sub_le_self _ k)]
  exact Lin.Map.image_le_iff.2 fun _ _ => by simp [Frames.part]

def ray (k : Fin 2) (J : Finset (Fin n)) (k' : Fin 2) (i : Fin n) : ℝ := if k' = k ∧ i ∈ J then 1 else 0

theorem le_twist_between {e : Fin 2 → Fin n → ℝ} {c c' u u' : ℝ} (d w : ℝ) (p : N ≤ twist c ((T.vertex b (r + u • e)).lattice D))
    (q : N ≤ twist c' ((T.vertex b (r + u' • e)).lattice D)) (m : t ∈ Set.Icc 0 1) (hw : t * u + (1 - t) * u' = w := by ring)
    (hd : d ≤ t * c + (1 - t) * c' := by linarith) : N ≤ twist d ((T.vertex b (r + w • e)).lattice D) := by
  refine ((le_inf p q).trans (T.concave _ _ _ _ _ _ m)).trans (twist_le_twist hd ?_)
  rw [show r + w • e = t • (r + u • e) + (1 - t) • (r + u' • e) by rw [← hw]; module]

def IsVal (N : K.Mod (Fin (Y.dim D))) (φ : SL(n, ℚ_[ℓ]) → (Fin 2 → Fin n → ℝ) → ℝ) : Prop := ∀ b r c, N ≤ twist c ((T.vertex b r).lattice D) ↔ c ≤ φ b r

theorem exists_isVal (z : N ≠ ⊥) (w : N ≲ Y.gauss.lattice D) : ∃ φ, IsVal T N φ := by
  refine ⟨fun b r => sSup {c | N ≤ twist c ((T.vertex b r).lattice D)}, fun b r c => ?_⟩
  replace w := w.trans (T.vertex_zero ▸ lattice_within T 1 0 b r D)
  beta_reduce
  generalize T.vertex b r = v at w
  refine ⟨fun h => le_csSup ?_ h, fun h => ?_⟩
  · by_contra u
    obtain ⟨t, l⟩ := within_ball_iff.1 (v.bounded D)
    refine z (le_bot_iff.1 (le_of_forall_le_sup_ball (fun s => ?_) (w.trans (v.bounded D))))
    obtain ⟨x, p, q⟩ := not_bddAbove_iff.1 u (s - t)
    simpa using le_trans p (twist_le_twist q.le l)
  · have f := within_sub_iff.1 (w.trans_le (v.lattice_le_sub D))
    obtain ⟨t, -, l⟩ := w.exists_pos
    refine (v.le_twist_iff f).2 (le_ball_iff_lead.2 fun s p => ?_)
    obtain ⟨x, m, q⟩ := exists_lt_of_lt_csSup ⟨-t, twist_le_iff.1 l⟩ ((lt_sub_iff_add_lt.1 p).trans_le h)
    exact lead_eq_bot ((v.le_twist_iff f).1 m) (by linarith)

variable [n.AtLeastTwo]

theorem ToricMetricLe.schwarz {T : Y.Toric G} (l : ToricMetricLe T b r b' r') (h : 0 ≤ E) :
    (T.vertex b r).lattice D ⊓ sub (Y.part D E) ≤ twist ((T.vertex b' r').height E - (T.vertex b r).height E) ((T.vertex b' r').lattice D) := by
  refine le_trans ?_ (twist_le_twist le_rfl (inf_le_left (b := sub (Y.part D E))))
  rw [lattice_inf_part _ h, lattice_inf_part _ h, twist_twist]
  exact twist_le_twist (by linarith) (act_mono _ (l.lattice _))

theorem lipschitz (b D) (J : Finset (Fin n)) (p : 0 ≤ ε) (e : r' = r + ε • ray k J) :
    (T.vertex b r').lattice D ≤ twist (-(deg D k * ε)) ((T.vertex b r).lattice D) := by
  simpa using lattice_le_twist T (fun k' => if k' = k then ε else 0) (b := b) (b' := b) (r := r') (r' := r) (fun k' i => by
    by_cases k' = k <;> by_cases i ∈ J <;> simp [*, ray, add_comm]) D

theorem le_parts (b r k D) (J : Finset (Fin n)) (p : 0 ≤ ε) (q : 0 ≤ s) (d : 0 < δ) : (T.vertex b (r + ε • ray k J)).lattice D ≤
    sub (J.sup fun i => Y.part D (.single (b • .coord k i) s)) ⊔ twist (-((J.card * s + δ) * ε)) ((T.vertex b r).lattice D) := by
  have n0 : (0 : ℝ) < n := mod_cast NeZero.pos n
  have e0 := div_pos d n0
  obtain ⟨m, h⟩ := Archimedean.arch (deg D k - (J.card * s + δ)) e0
  induction m using Nat.strong_induction_on generalizing D with | _ m ih
  obtain l | l := le_or_gt (deg D k) (J.card * s + δ)
  · exact le_sup_of_le_right ((lipschitz T b D J p rfl).trans (twist_le_twist (by gcongr) le_rfl))
  obtain _ | m := m
  · rw [zero_smul] at h; linarith
  refine ((T.graded b _).lattice_eq (k := k) (e := fun i => if i ∈ J then s else δ / n) (fun _ => rfl) (fun _ => by positivity) (le_trans ?_ l.le)).trans_le
    (Finset.sup_le fun i _ => ?_)
  · refine (Finset.sum_le_sum (g := fun i => (if i ∈ J then s else 0) + δ / n) fun i _ => by split <;> linarith).trans ?_
    simp [Finset.sum_add_distrib, mul_div_cancel₀ _ n0.ne']
  split <;> rename_i j
  · exact inf_le_of_right_le (le_sup_of_le_left (sub_le_sub_iff_le.2 (Finset.le_sup_of_le j le_rfl)))
  have z : 0 ≤ Finsupp.single (b • Wall.coord k i) (δ / n) := Finsupp.single_nonneg.2 e0.le
  rw [lattice_inf_part _ z]
  refine (twist_le_twist le_rfl (act_mono _ (ih m m.lt_succ_self _ (by simp at h ⊢; linarith)))).trans ?_
  rw [act_sup, Hom.map_sup, act_sub, twist_sub, act_twist, twist_comm]
  refine sup_le_sup (sub_le_sub_iff_le.2 ?_) (twist_le_twist le_rfl ?_)
  · exact Lin.Map.image_le_iff.2 (Finset.sup_le fun u m => Lin.Map.image_le_iff.1 (Finset.le_sup_of_le m (image_part_le z (Finsupp.single_nonneg.2 q))))
  · simpa [height_single, ray, j] using (lattice_inf_part (T.vertex b r) (D := D) z).ge.trans inf_le_left

end SteinbergForms.Cover.Flags
