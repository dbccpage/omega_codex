import Gln.GaussianModel.Foundations.Lines.Graph.Main
import Gln.GaussianModel.Foundations.Lines.Correspondences.Main

noncomputable section
namespace GaussianFoundations.Lines.Points
open Filter Topology
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j k : Λ} {P S : Set Λ} {T : Tripod L i} {T' : Tripod L j} {B : Tripod L k}
  {p p' q D D' : ℝ → L} {κ κ' c ε : ℝ} {W : L}

structure Uniform (i : Λ) (κ : ℝ) (p : ℝ → L) : Prop where
  flag : IsFlag p
  lies (c : ℝ) : Lies {i} (p c)
  corank {c : ℝ} : 0 ≤ c → excess {i} ⊤ (p c) = .ofReal (κ * c)

theorem Uniform.ne_top (h : Uniform i T.unit p) (hc : 0 < c) : p c ≠ ⊤ := fun e => by
  have := h.corank hc.le
  rw [e, excess_of_le {i} le_rfl, eq_comm, ENNReal.ofReal_eq_zero] at this
  exact this.not_gt (mul_pos T.unit_pos hc)

theorem Uniform.excess_le (h : Uniform i T.unit p) (hc : 0 ≤ c) (l : W ≤ p c) (e : ⊤ ≤ T.deg (c + ε) ⊔ W) (hW : Lies {i} W) :
    excess {i} (p c) W ≤ .ofReal (T.unit * ε) := by
  have := h.lies
  apply ENNReal.le_of_add_le_add_left (ENNReal.ofReal_ne_top (r := T.unit * c))
  calc _ = excess {i} (T.deg (c + ε) ⊔ W) W := by rw [← h.corank hc, ← excess_add {i} le_top l, top_unique e]
    _ ≤ rank {i} (T.deg (c + ε)) := by rw [excess_sup_self {i}]; exact excess_le_rank _ _ _
    _ ≤ _ := by rw [T.rank_deg, mul_add]; exact ENNReal.ofReal_add_le

theorem Uniform.eq_spans (h : Uniform i T.unit p) (d : T.IsGraph T' D) {Z : ℝ → L} (hi : i ∉ S) (hj : j ∈ S) (hZ : ∀ ε, Lies S (Z ε))
    (n : ∀ ε > 0, Z ε ≠ ⊤) (hc : 0 ≤ c) (box : ∀ ε > 0, D (c + ε) ≤ p c ⊔ Z ε) : p c = ⨆ ε > 0, span S (Z ε) (D (c + ε)) := by
  have := h.lies
  have l : ⨆ ε > 0, span S (Z ε) (D (c + ε)) ≤ p c := iSup₂_le fun ε e => span_le (box ε e)
  have hW : Lies {i} (⨆ ε > 0, span S (Z ε) (D (c + ε))) := by legs
  refine le_antisymm (le_of_excess_le_fun {i} (T.unit * ·) (eventually_nhdsWithin_of_forall fun ε e => ?_)) l
  refine h.excess_le hc l (Exact.le_of_le_sup {i} ?_ (n ε e)) hW
  rw [← (d.isCompl (c + ε)).sup_eq_top, sup_assoc]
  refine sup_le_sup_left ((le_span_sup S (Z ε) _).trans (sup_le_sup_right ?_ _)) _
  exact le_iSup₂ (f := fun ε (_ : ε > 0) => span S (Z ε) (D (c + ε))) ε e

theorem box_symm {L : Type} [CompleteLattice L] {D p q : ℝ → L} (h : Box D p q) : Box D q p := fun u v => by
  rw [add_comm, sup_comm]; exact h v u

structure Matches (T : Tripod L i) (T' : Tripod L j) (p q : ℝ → L) : Prop where
  isGraph : T.IsGraph T' (T.graph T')
  left : Uniform i T.unit p
  right : Uniform j T'.unit q
  box : Box (T.graph T') p q

namespace Matches

theorem of (d : T.IsGraph T' D) (hp : Uniform i T.unit p) (hq : Uniform j T'.unit q) (b : Box D p q) : Matches T T' p q :=
  ⟨d.eq_graph ▸ d, hp, hq, d.eq_graph ▸ b⟩

theorem hasGraph (h : Matches T T' p q) : T.HasGraph T' := ⟨_, h.isGraph⟩
theorem box_of (h : Matches T T' p q) (d : T.IsGraph T' D) : Box D p q := d.eq_graph ▸ h.box
theorem symm (h : Matches T T' p q) : Matches T' T q p := .of h.isGraph.symm h.right h.left (box_symm h.box)

theorem eq_spans (h : Matches T T' p q) (hc : 0 ≤ c) : p c = ⨆ ε > 0, span {j} (q ε) (T.graph T' (c + ε)) :=
  h.left.eq_spans h.isGraph h.isGraph.ne rfl h.right.lies (fun _ => h.right.ne_top) hc fun _ _ => h.box _ _

theorem unique (h : Matches T T' p q) (h' : Matches T T' p' q) : p = p' := funext fun c => by
  obtain hc | hc := le_total c 0
  · rw [h.left.flag.top hc, h'.left.flag.top hc]
  · rw [h.eq_spans hc, h'.eq_spans hc]

theorem ground (h : Matches T T' p q) {P : L → Prop} (g : IsGround P) (hD : ∀ c, P (T.graph T' c)) (hq : ∀ c, P (q c)) (c) :
    P (p c) := by
  obtain hc | hc := le_total c 0
  · exact h.left.flag.top hc ▸ g.top
  · exact h.eq_spans hc ▸ g.iSup fun _ => g.iSup fun _ => g.span (h.right.lies _) (hq _) (hD _)

theorem carries (h : Matches T B p q) (h' : Matches T' B p' q) {g : Corr L i j P} (iso : g.IsIso T T') (hk : k ∈ P) :
    g.Carries p p' := fun c => by
  obtain hc | hc := le_total c 0
  · rw [h.left.flag.top hc, h'.left.flag.top hc]; exact iso.top
  · rw [h.eq_spans hc, h'.eq_spans hc]
    exact g.iSup fun _ => g.iSup fun _ => g.span (iso.carries h.isGraph h'.isGraph hk _) _ _ (by simpa) (h.right.lies _)

theorem trans (h : Matches T B p q) (h' : Matches T' B p' q) (d : T.HasGraph T') : Matches T T' p p' := by
  obtain ⟨D, d⟩ := d
  have := h.left.lies; have := h'.left.lies; have := h.right.lies; have := h.isGraph.ne; have := h'.isGraph.ne
  refine .of d h.left h'.left fun u v => d.le_of_forall_gt fun δ e => Exact.le_of_le_sup {i, j} ?_ (h.right.ne_top (half_pos e))
  rw [show u + v + δ = u + δ / 2 + (v + δ / 2) by ring, sup_sup_distrib_right]
  exact (d.box_three h.isGraph h'.isGraph _ _).trans (sup_le_sup (h.box _ _) (h'.box _ _))

theorem exists_image (h : Matches T B p q) {g : Corr L i j P} (iso : g.IsIso T T') (hk : k ∈ P) : ∃ p', Matches T' B p' q := by
  obtain ⟨D, d, hD⟩ := iso.exists_graph h.isGraph hk
  have this (c) : ∃ X, g (p c) X := by
    obtain hc | hc := le_total c 0
    · rw [h.left.flag.top hc]; exact ⟨_, iso.top⟩
    · rw [h.eq_spans hc]
      exact ⟨_, g.iSup fun _ => g.iSup fun _ => g.span (hD _) _ _ (by simpa) (h.right.lies _)⟩
  choose p' hp using this
  have := h.right.lies
  refine ⟨p', .of d ⟨Corr.Carries.isFlag hp iso.top h.left.flag, fun c => g.lies_one (hp c) (h.left.lies c), fun {c} hc => ?_⟩ h.right
    ((hD.box_iff hp iso.top q).2 h.box)⟩
  have := T.unit_pos; have := T'.unit_pos
  rw [g.excess_one iso.top (hp c) lies_top (h.left.lies c), h.left.corank hc, iso.ratio, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

end Matches
end GaussianFoundations.Lines.Points
