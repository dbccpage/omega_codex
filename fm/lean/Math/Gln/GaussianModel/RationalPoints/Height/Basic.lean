import Gln.GaussianModel.RationalPoints.Height.Defs
import Gln.GaussianModel.RationalPoints.Height.TateLimit

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology GaussianFoundations.Points.Height
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L']
  {P Q : Point k L} {K : Class L} {c : ℝ}

theorem _root_.GaussianFoundations.Ext.dilates (φ : Ext L L') : ScalesHeights (φ.toPHom ⊤) 1 :=
  ⟨fun _ _ => id, fun g X _ => φ.map_perm g X, fun _ => φ.bdl_iff.2, fun _ h => by simp [φ.ht_eq h]⟩

namespace Point

theorem tate_eq (P : Point k L) (r : ℕ) : P.tateHeightQuotient r = (2 ^ r • P).naive / 4 ^ r := by rw [naive, P.nsmul_apply _ .line]; rfl

theorem system_pencil (h : Bdl (P line)) (H : Gauge k L) : H.system P (binary k 1) = H.toFun (P pencil) :=
  H.system_eq h (σ := fun a p => pen p a) (free_binary 1) (by rw [binary, pow_one]; congr 1; ext; simp [pencil_eq₂, eq_comm])

theorem canonical_le_pencil (h : Bdl (P line)) : P.canonical ≤ ht (P pencil) := (canonical_le_delta h).trans_eq (system_pencil h _)

theorem pencil_le (h : Bdl (P line)) : ht (P pencil) ≤ 2 * P.naive - P.canonical := (system_pencil h (plain k L)).ge.trans (delta_one_le h)

theorem canonical_le_naive (h : Bdl (P line)) : P.canonical ≤ P.naive := by linarith [canonical_le_pencil h, pencil_le h]

theorem naive_nonneg (h : Bdl (P line)) : 0 ≤ P.naive := (canonical_nonneg h).trans (canonical_le_naive h)

theorem slack_nonneg (h : Bdl (P line)) : 0 ≤ P.slack := sub_nonneg.2 (canonical_le_naive h)

theorem canonical_two_pow (h : Bdl (P line)) (r : ℕ) : (2 ^ r • P).canonical = 4 ^ r * P.canonical := by
  refine Tendsto.limUnder_eq ((((tendsto_tate h).comp (tendsto_add_atTop_nat r)).const_mul _).congr fun n => ?_)
  simp only [Function.comp, tate_eq, pow_add, mul_smul]; field_simp

theorem slack_two_pow (h : Bdl (P line)) (r : ℕ) : (2 ^ r • P).slack = 4 ^ r * (P.tateHeightQuotient r - P.canonical) := by
  rw [slack, canonical_two_pow h, tate_eq]; field_simp

theorem canonical_le_tate (h : Bdl (P line)) (r) : P.canonical ≤ P.tateHeightQuotient r := by
  have := slack_nonneg (smul_mem (2 ^ r : ℕ) h)
  rw [slack_two_pow h] at this; simpa

theorem tate_le (h : Bdl (P line)) (r) : P.tateHeightQuotient r ≤ P.canonical + 2 * P.slack := by
  obtain ⟨n, q, f⟩ := hasForms_pow (k := k) r
  have a := (isImage_nsmul P _).naive_le h f
  rify at q; rw [tate_eq, div_le_iff₀ (by positivity), slack, ← q]
  nlinarith [delta_one_le h, delta_succ h 1, n.cast_nonneg (α := ℝ)]

theorem canonical_of_neutral (h : Neutral (P line)) : P.canonical = 0 :=
  le_antisymm (by simpa [naive, h.2] using canonical_le_naive h.1) (canonical_nonneg h.1)

@[simp] theorem canonical_zero : (0 : Point k L).canonical = 0 := canonical_of_neutral zero_mem
@[simp] theorem naive_zero : (0 : Point k L).naive = 0 := by simp [naive, (zero_mem (K := Neutral)).2]
@[simp] theorem slack_zero : (0 : Point k L).slack = 0 := by simp [slack]

section
variable {φ : PHom K L'} [s : φ.KeepsScalars k] (m : K (P line)) (h : Bdl (P line))
include m h

theorem canonical_push (e : ∀ {X : L.Sub (Fin 4)}, K X → Bdl X → ht (φ X) = c * ht X) : (P.push φ).canonical = c * P.canonical := by
  have := s.hasScalars
  refine Tendsto.limUnder_eq (((tendsto_tate h).const_mul c).congr fun r => ?_)
  rw [tateHeightQuotient, tateHeightQuotient, push_apply φ m, e (mem m _) (mem h _)]; ring

theorem canonical_push_le (e : ∀ {X : L.Sub (Fin 4)}, K X → Bdl X → Bdl (φ X) ∧ ht (φ X) ≤ c * ht X) : (P.push φ).canonical ≤ c * P.canonical := by
  have := s.hasScalars
  refine le_of_tendsto_of_tendsto' (tendsto_tate (push_apply (E := line) φ m ▸ (e m h).1)) ((tendsto_tate h).const_mul c) fun r => ?_
  grw [tateHeightQuotient, tateHeightQuotient, push_apply φ m, (e (mem m _) (mem h _)).2]; simp only [mul_div_assoc, le_refl]

theorem _root_.GaussianFoundations.Points.ScalesHeights.bundle_push_line (d : ScalesHeights φ c) : Bdl (P.push φ line) := push_apply (E := line) φ m ▸ d.mapIsBundle m h

theorem _root_.GaussianFoundations.Points.ScalesHeights.naive (d : ScalesHeights φ c) : (P.push φ).naive = c * P.naive := by
  rw [Point.naive, Point.naive, push_apply φ m, d.ht_eq m h, mul_div_assoc]

theorem _root_.GaussianFoundations.Points.ScalesHeights.canonical (d : ScalesHeights φ c) : (P.push φ).canonical = c * P.canonical := canonical_push m h d.ht_eq

theorem _root_.GaussianFoundations.Points.ScalesHeights.slack (d : ScalesHeights φ c) : (P.push φ).slack = c * P.slack := by
  rw [Point.slack, Point.slack, d.naive m h, d.canonical m h, mul_sub]

end

theorem canonical_copy (h : Bdl (P line)) (g) : (P.copy g).canonical = P.canonical :=
  (canonical_push (c := 1) (φ := (perm g).toPHom ⊤) trivial h fun _ h => by simp [ht_perm g h]).trans (one_mul _)

theorem naive_copy (h : Bdl (P line)) (g) : (P.copy g).naive = P.naive := by simp [naive, ht_perm g h]

theorem slack_copy (h : Bdl (P line)) (g) : (P.copy g).slack = P.slack := by rw [slack, slack, naive_copy h, canonical_copy h]

end Point
end GaussianFoundations.Points
