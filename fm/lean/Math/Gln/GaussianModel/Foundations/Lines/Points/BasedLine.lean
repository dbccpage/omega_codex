import Gln.GaussianModel.Foundations.Lines.Points.Basic

noncomputable section
namespace GaussianFoundations.Lines.Line
open Points
variable {N L ι : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' r'' : N} {A : Line L r} {A' : Line L r'} {A'' : Line L r''}
  {k l : Fin 8} {P : Set (N × Fin 8)} {D : ℝ → L} {Y : L} {c u v w : ℝ}

theorem exists_copy (A : Line L r) (σ : Equiv.Perm (Fin 8)) : ∃ e : Relabel (N × Fin 8) L, (∀ k, e.leg (r, k) = (r, σ k)) ∧
    (∀ i, i.1 ≠ r → e.leg i = i) ∧ (∀ k t, e.map ((A.tripod k).deg t) = (A.tripod (σ k)).deg t) ∧
      ∀ (a : A.Point) k t, e.map (a.step k t) = a.step (σ k) t := by
  induction hn : σ.support.card using Nat.strong_induction_on generalizing σ with | _ n ih
  by_cases! h : ∀ k, σ k = k
  · obtain rfl : σ = 1 := Equiv.ext h
    exact ⟨⟨1, .refl _, .rfl, by simp, by simp⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨k, hk⟩ := h
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := ih _ (hn ▸ Equiv.Perm.card_support_swap_mul hk) _ rfl
  have row (m) : (A.swap k (σ k)).leg (e.leg (r, m)) = (r, σ m) := by simp [h₁]
  refine ⟨⟨e.leg.trans (A.swap k (σ k)).leg, e.map.trans (A.swap k (σ k)).map, (A.swap _ _).free_iff.trans e.free_iff,
    fun hX hY => ?_, fun {X} hX => ?_⟩, row, fun i hi => ?_, fun m t => ?_, by simp [h₄]⟩
  · rw [Equiv.coe_trans, Set.image_comp]
    exact ((A.swap _ _).excess_eq (e.lies_iff.2 hX) (e.lies_iff.2 hY)).trans (e.excess_eq hX hY)
  · have this {i} (hi : (A.swap k (σ k)).leg (e.leg i) = i) : e.leg i = i := by
      obtain ⟨s, m⟩ := i
      obtain rfl | n := eq_or_ne s r
      · have := σ.injective; rw [row] at hi; simp [h₁]; grind
      · exact h₂ _ n
    rw [OrderIso.trans_apply, e.fixed (hX.mono' fun _ => this)]
    exact Relabel.fixed _ (hX.mono' fun i hi => (congrArg _ (this hi).symm).trans hi)
  · rw [Equiv.trans_apply, h₂ i hi, A.swap_leg_of_ne _ _ (by grind) (by grind)]
  · rw [OrderIso.trans_apply, h₃, swap_deg, Equiv.Perm.mul_apply, Equiv.swap_apply_self]

namespace Point
variable {a b : A.Point}

def Apart (a b : A.Point) : Prop := ∀ k t {s c}, 0 ≤ s → 0 ≤ c →
  rank {(r, k)} ((A.tripod k).deg t ⊓ a.step k s ⊓ b.step k c) = .ofReal ((A.tripod k).unit * (t - s - c))

def Apart.tripod (H : Apart a b) (k) : Tripod L (r, k) :=
  { a.graded k with m := b.step k, flag_m := b.flag k, lies_m := b.lies k, rank_eq := H k }

theorem Apart.symm (H : Apart a b) : Apart b a := fun k => (H.tripod k).flip.rank_eq

theorem apart_zero (h : a ≠ 0) : Apart 0 a := fun k t _ _ => rank_piece_step h k t

theorem Apart.isGraph (H : Apart a b) (ne : k ≠ l) (h : ∀ {c}, 0 < c → (a.graded k).Hom (a.graded l) (A.diag k l c)) :
    (H.tripod k).IsGraph (H.tripod l) (A.diag k l) :=
  { A.isGraph ne with homogeneous := h, box := b.box ne }

theorem exists_scaling (H : Apart 0 a) (ne : k ≠ l) : ∃ g : Corr L (r, k) (r, k) {(r, l)}, g.IsIso (A.tripod k) (H.tripod k) := by
  obtain ⟨m, hk, hl, -⟩ := exists_column k l l
  obtain ⟨g, hg⟩ := Corr.exists_scaling {(r, l)} (A.tripod m) (A.tripod k).toGraded (H.tripod m) rfl
  exact ⟨g, hg rfl rfl (A.isGraph hk.symm) (a.box hk.symm)⟩

theorem homogeneous (a : A.Point) (h : k ≠ l) (hc : 0 < c) :
    Homogeneous (total (A.tripod k).deg (A.tripod l).deg) (total (a.step k) (a.step l)) (A.diag k l c) := by
  obtain rfl | n := eq_or_ne a 0
  · exact (A.isGraph h).homogeneous hc
  have H := apart_zero n
  obtain ⟨g, hg⟩ := exists_scaling H h
  obtain ⟨f, hf⟩ := exists_scaling H h.symm
  obtain ⟨D, d, gD⟩ := hg.exists_graph (A.isGraph h)
  obtain ⟨D', d', fD⟩ := hf.exists_graph d.symm
  rw [(H.isGraph h (A.isGraph h).homogeneous).unique d'.symm]
  exact (hf.straight (hg.straight (A.straight h) gD).symm fD).symm c hc

def Apart.line (H : Apart a b) : Line L r :=
  { A with
    tripod := H.tripod, unit_eq := A.unit_eq
    isGraph := fun h => H.isGraph h (a.homogeneous h)
    straight := fun h _ => b.homogeneous h
    copy := fun σ => (A.exists_copy σ).imp fun _ ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, fun k t => ⟨h₃ k t, h₄ a k t, h₄ b k t⟩⟩ }

theorem apart (h : a ≠ b) : Apart a b := by
  obtain rfl | n := eq_or_ne a 0
  · exact apart_zero h.symm
  · exact apart_zero (A := (apart_zero n).symm.line) (a := ⟨b.step, b.flag, b.lies, b.corank, b.box⟩)
      fun e => h (Point.ext (congrArg Point.step e).symm)

end Point

section
variable (A) (a b : A.Point) (h : a ≠ b) (k)

def about (A : Line L r) (a b : A.Point) (h : a ≠ b) : Line L r :=
  { A with
    tripod k := { a.graded k with m := b.step k, flag_m := b.flag k, lies_m := b.lies k, rank_eq := Point.apart h k }
    unit_eq := A.unit_eq, isGraph := (Point.apart h).line.isGraph, straight := (Point.apart h).line.straight
    copy := (Point.apart h).line.copy }

@[simp] theorem about_unit : (A.about a b h).unit = A.unit := rfl
@[simp] theorem about_diag : (A.about a b h).diag = A.diag := rfl
@[simp] theorem about_toGraded : ((A.about a b h).tripod k).toGraded = a.graded k := rfl
@[simp] theorem about_m : ((A.about a b h).tripod k).m = b.step k := rfl
theorem about_zero_one : A.about 0 1 zero_ne_one = A := rfl

def aboutEquiv : A.Point ≃ (A.about a b h).Point where
  toFun z := ⟨z.step, z.flag, z.lies, z.corank, z.box⟩
  invFun z := ⟨z.step, z.flag, z.lies, z.corank, z.box⟩

@[simp] theorem aboutEquiv_step (z) : (A.aboutEquiv a b h z).step = z.step := rfl
@[simp] theorem aboutEquiv_symm_step (z) : ((A.aboutEquiv a b h).symm z).step = z.step := rfl
@[simp] theorem aboutEquiv_left : A.aboutEquiv a b h a = 0 := rfl
@[simp] theorem aboutEquiv_right : A.aboutEquiv a b h b = 1 := rfl

instance [Infinite A.Point] : Infinite (A.about a b h).Point := (A.aboutEquiv a b h).infinite_iff.1 ‹_›

instance [H : A.Closed] : (A.about a b h).Closed :=
  ⟨inferInstance, fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => (H.exists_point h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).imp' (A.aboutEquiv a b h) fun _ => id⟩
end

end GaussianFoundations.Lines.Line
