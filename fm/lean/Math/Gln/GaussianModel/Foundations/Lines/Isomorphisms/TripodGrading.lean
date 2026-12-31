import Gln.GaussianModel.Foundations.Lines.Space.Main
import Gln.GaussianModel.Foundations.Statement.LinesOfPrimes

noncomputable section
namespace GaussianFoundations.Lines.Isom
open Space.Sub Filter Topology ENNReal
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {E : Space Ω} {X Y : E.Sub} {A : Flags Ω} {r s t : ℝ}

theorem rank_sup (d : Disjoint X Y) : (X ⊔ Y).rank = X.rank + Y.rank := by
  simp only [rank_eq]; rw [isExcess.sup_eq, sup_bot_eq, ← isExcess.inf_right, d.eq_bot]

theorem eq_of_rank (l : X ≤ Y) (x : X.rank = .ofReal r) (y : Y.rank = .ofReal r) : X = Y :=
  isExcess.eq_of_rank_le l (y.trans x.symm).le (x.trans_ne ofReal_ne_top)

theorem sup_eq_of_rank {Z : E.Sub} (d : Disjoint X Y) (l : X ⊔ Y ≤ Z) (x : X.rank = .ofReal r) (y : Y.rank = .ofReal s)
    (z : Z.rank = .ofReal t) (e : t = r + s) : X ⊔ Y = Z :=
  eq_of_rank l ((z ▸ rank_mono l).antisymm (by rw [rank_sup d, x, y, e]; exact ofReal_add_le)) z

abbrev piece (A : Flags Ω) (s t : ℝ) : A.space.Sub := A.deg t ⊓ A.x s

abbrev flip (A : Flags Ω) : Flags Ω := A.about A.m A.x

section
variable (h : A.IsTripod)
include h

theorem isTripod_flip : (flip A).IsTripod :=
  ⟨h.mono, h.union, h.isSpace, h.flag_m, h.flag_x, h.unit_pos, fun t _ _ a c => by rw [inf_right_comm, sub_right_comm]; exact h.rank t c a⟩

theorem rank_piece (p : 0 ≤ s) (t) : (piece A s t).rank = .ofReal (A.unit * (t - s)) := by simpa [h.flag_m.top] using h.rank t p le_rfl
theorem rank_deg (t) : (A.deg t).rank = .ofReal (A.unit * t) := by simpa [piece, h.flag_x.top] using rank_piece h le_rfl t
theorem x_max (s) : A.x (max s 0) = A.x s := by obtain l | l := le_total s 0 <;> simp [l, h.flag_x.top]

theorem deg_eq_bot (l : t ≤ 0) : A.deg t = ⊥ := by
  rw [← rank_eq_zero, rank_deg h, ofReal_eq_zero]; exact mul_nonpos_of_nonneg_of_nonpos h.unit_pos.le l

theorem piece_mono {s' t'} (l : s' ≤ s) (l' : t ≤ t') : piece A s t ≤ piece A s' t' := inf_le_inf (h.mono l') (h.flag_x.anti l)

theorem disjoint_deg (p : 0 ≤ s) : Disjoint (A.deg s) (A.x s) := disjoint_iff.2 (by simpa using rank_piece h p s)

theorem piece_sup (p : 0 ≤ r) (l : r ≤ s) (l' : s ≤ t) : piece A r s ⊔ piece A s t = piece A r t :=
  sup_eq_of_rank ((disjoint_deg h (p.trans l)).mono inf_le_left inf_le_right) (sup_le (piece_mono h le_rfl l') (piece_mono h l le_rfl))
    (rank_piece h p s) (rank_piece h (p.trans l) t) (rank_piece h p t) (by ring)

theorem deg_sup (p : 0 ≤ s) (l : s ≤ t) : A.deg s ⊔ piece A s t = A.deg t := by simpa [piece, h.flag_x.top] using piece_sup h le_rfl p l

theorem iSup_deg_inf (X : A.space.Sub) : ⨆ t, A.deg t ⊓ X = X := by
  simpa [h.union, inf_comm] using (inf_iSup h.mono.directed_le X).symm

theorem isCompl_piece (p : 0 ≤ s) (l : s ≤ t) : IsCompl (piece A s t) (A.m (t - s)) := by
  have q := sub_nonneg.2 l
  have d : Disjoint (piece A s t) (A.m (t - s)) := disjoint_iff.2 (by simpa using h.rank t p q)
  refine ⟨d, codisjoint_iff_le_sup.2 (h.union ▸ iSup_le fun w => (h.mono (le_max_left w t)).trans ?_)⟩
  rw [← sup_eq_of_rank (d.mono_right inf_le_right) (sup_le (inf_le_of_left_le (h.mono (le_max_right w t))) inf_le_left)
    (rank_piece h p t) (rank_piece (isTripod_flip h) q _) (rank_deg h _) (show _ = _ + A.unit * _ by ring)]
  exact sup_le_sup_left inf_le_right _

theorem piece_le {Z} (l : ∀ s' > s, ∀ t' < t, piece A s' t' ≤ Z) : piece A s t ≤ Z := by
  have r s t : (piece A s t).rank = .ofReal (A.unit * (t - max s 0)) := by rw [piece, ← x_max h, rank_piece h (le_max_right ..)]
  refine inf_eq_left.1 (eq_of_rank inf_le_left (((rank_mono inf_le_left).trans (r s t).le).antisymm ?_) (r s t))
  have c : Continuous fun e : ℝ => ENNReal.ofReal (A.unit * (t - e - max (s + e) 0)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto (x := 𝓝[>] 0) ((c.tendsto' 0 _ (by simp)).mono_left inf_le_left) (eventually_nhdsWithin_of_forall fun e (p : 0 < e) => ?_)
  exact (r ..).ge.trans (rank_mono (le_inf (piece_mono h (by linarith) (by linarith)) (l _ (by linarith) _ (by linarith))))

end

section
variable {P : ℝ → ℝ → E.Sub} {m : ℝ → E.Sub} (h : IsIntervalTripod P m)
include h

theorem gradedPiece_mono {u} (p : 0 ≤ r) (l : r ≤ s) (l' : s ≤ t) (l'' : t ≤ u) : P s t ≤ P r u :=
  (le_sup_right.trans (h.sum p l l').2.ge).trans (le_sup_left.trans (h.sum p (l.trans l') l'').2.ge)

theorem gradedPiece_inf_iSup (p : 0 ≤ s) (q : 0 ≤ t) : P 0 t ⊓ ⨆ u ≥ s, P s u = P s (max s t) := by
  have key {t} (l : s ≤ t) : P 0 t ⊓ ⨆ u ≥ s, P s u = P s t := by
    refine le_antisymm ?_ (le_inf (gradedPiece_mono h le_rfl p l le_rfl) (le_biSup _ l))
    have mono : Monotone fun u => P s (max t u) := fun _ _ k => gradedPiece_mono h p le_rfl (le_max_of_le_left l) (by gcongr)
    grw [show ⨆ u ≥ s, P s u ≤ ⨆ u, P s (max t u) from iSup_mono fun u => iSup_le fun k => gradedPiece_mono h p le_rfl k (by simp),
      inf_iSup mono.directed_le]
    refine iSup_le fun u => ?_
    rw [(h.sum p l (le_max_left t u)).2, inf_comm, sup_inf_assoc_of_le _ (gradedPiece_mono h le_rfl p l le_rfl),
      (h.sum le_rfl (p.trans l) (le_max_left t u)).1.symm.eq_bot, sup_bot_eq]
  obtain l | l := le_total s t
  · rw [key l, max_eq_right l]
  · have z : P s s = ⊥ := by simpa using h.rank p le_rfl
    rw [max_eq_left l, z, eq_bot_iff, ← z, ← key le_rfl]; exact inf_le_inf_right _ (gradedPiece_mono h le_rfl le_rfl q l)

theorem rank_gradedPiece_inf {c} (p : 0 ≤ s) (l : s ≤ t) (q : 0 ≤ c) : (P s t ⊓ m c).rank = .ofReal (t - s - c) := by
  have l' : s ≤ s + c := by simpa
  have k : IsCompl (P s (s + c)) (m c) := by simpa using h.compl p l'
  obtain a | a := le_total t (s + c)
  · rw [ofReal_of_nonpos (by linarith), rank_eq_zero, (k.1.mono_left (gradedPiece_mono h p le_rfl l a)).eq_bot]
  · have := rank_sup (k.1.mono_right (inf_le_left (b := P s t)))
    rw [← sup_inf_assoc_of_le _ (gradedPiece_mono h p le_rfl l' a), k.sup_eq_top, top_inf_eq, h.rank p l, h.rank p l', add_sub_cancel_left] at this
    rw [ofReal_sub _ q, this, inf_comm, ENNReal.add_sub_cancel_left ofReal_ne_top]

end

theorem _root_.GaussianFoundations.Lines.Flags.definition31 (A : Flags Ω) : A.UnitTripodIffIntervalTripod := by
  constructor
  · rintro ⟨h, u⟩
    have e w : piece A 0 w = A.deg w := by simp [h.flag_x.top]
    have x c : ⨆ t ≥ c, piece A c t = A.x c := le_antisymm (by simp)
      ((iSup_deg_inf h _).ge.trans (iSup_le fun t => le_iSup₂_of_le (max c t) (le_max_left ..) (piece_mono h le_rfl (by simp))))
    refine ⟨piece A, ⟨fun p _ => by simp [rank_piece h p, u], fun p l l' => ⟨?_, (piece_sup h p l l').symm⟩, fun _ => e _ ▸ h.isSpace _,
      (x 0).trans (h.flag_x.top le_rfl), h.flag_m, isCompl_piece h⟩, fun w => ?_, fun c => by rw [x, x_max h]⟩
    · exact (disjoint_deg h (p.trans l)).mono inf_le_left inf_le_right
    · rw [e]; obtain l | l := le_total w 0 <;> simp [l, deg_eq_bot h]
  · rintro ⟨P, h, d, x⟩
    have u : A.unit = 1 := by simp [Flags.unit, d, h.rank]
    have p (t : ℝ) := le_max_right t 0
    refine ⟨⟨fun s t l => ?_, ?_, fun t => d t ▸ h.isSpace (p t), ⟨fun s t l => ?_, fun l => ?_⟩, h.flag, by simp [u], fun t a c q q' => ?_⟩, u⟩
    · rw [d, d]; exact gradedPiece_mono h le_rfl le_rfl (p s) (by gcongr)
    · exact top_unique (h.union ▸ iSup_mono fun w => iSup_le fun l => by rw [d, max_eq_left l])
    · have l : max s 0 ≤ max t 0 := by gcongr
      rw [x, x]; exact iSup₂_mono' fun u k => ⟨u, l.trans k, gradedPiece_mono h (p s) l k le_rfl⟩
    · rw [x, max_eq_right l, h.union]
    · rw [d, x, gradedPiece_inf_iSup h (p a) (p t), rank_gradedPiece_inf h (p a) (le_max_left ..) q', u, one_mul, max_eq_left q]
      obtain l | l := le_total a t
      · simp [l, q.trans l]
      · rw [max_eq_left (max_le l q), ofReal_of_nonpos, ofReal_of_nonpos] <;> linarith

end GaussianFoundations.Lines.Isom
