import Gln.GaussianModel.Foundations.RiemannRoch.Main
import Gln.GaussianModel.Foundations.Integers.Basic

noncomputable section
namespace GaussianFoundations.Points.Closed
open Lin.Sub Filter Topology Galois RiemannRochFamily
variable {K W : Lin} [World K] {ι κ : Type} [Finite ι] [Finite κ] {r a : ℝ}

structure Similar [Sited W] [Degrees W] (e : SitedFieldEmbedding W K) (r : ℝ) : Prop where
  pos : 0 < r
  bdl_iff {ι : Type} [Finite ι] {X : W.Sub ι} : Bdl (e X) ↔ Bdl X
  ht_eq {ι : Type} [Finite ι] {X : W.Sub ι} : Bdl X → ht (e X) = r * ht X
  const {ι : Type} [Finite ι] {Y : K.Sub ι} : Neutral Y → ∃ X, e X = Y
  steps {ι : Type} [Finite ι] {Y' Y : W.Sub ι} : IsSubbundlePair (e Y') (e Y) → ∀ a, ∃ X, e X = step (e Y') (e Y) a

namespace Similar
section
variable [Sited W] [Degrees W] {e : SitedFieldEmbedding W K} (h : Similar e r) {X Y' Y : W.Sub ι}
include h

theorem neutral_iff : Neutral (e X) ↔ Neutral X := by
  rw [GaussianFoundations.neutral_iff, h.bdl_iff]; exact and_congr_right fun b => by simp [h.ht_eq b, h.pos.ne']

theorem isSubbundlePair_map₂ (q : IsSubbundlePair Y' Y) : IsSubbundlePair (e Y') (e Y) := ⟨h.bdl_iff.2 q.1, h.bdl_iff.2 q.2, e.mono q.3⟩

theorem exists_step (q : IsSubbundlePair Y' Y) (a : ℝ) : ∃ X, Bdl X ∧ Y' ≤ X ∧ X ≤ Y ∧ e X = step (e Y') (e Y) (r * a) ∧
    h0 (e Y') (e Y) (-(r * a)) = r * (ht Y' - ht X - a * (rk X - rk Y')) := by
  have s := h.isSubbundlePair_map₂ q
  obtain ⟨X, x⟩ := h.steps s (r * a)
  have b := h.bdl_iff.1 (x ▸ bundle_step s _)
  refine ⟨X, b, e.le_iff.1 (x ▸ le_step s _), e.le_iff.1 (x ▸ step_le s _), x, ?_⟩
  rw [h0_step s, ← x, h.ht_eq b, h.ht_eq q.1, e.rk_eq, e.rk_eq]; ring

theorem slopesLe (q : IsSubbundlePair Y' Y) (s : SlopesLe 0 Y' Y a) : SlopesLe 0 (e Y') (e Y) (r * a) := by
  obtain ⟨X, b, l, l', -, x⟩ := h.exists_step q a
  rw [slopesLe_iff (h.isSubbundlePair_map₂ q), x]
  exact mul_nonpos_of_nonneg_of_nonpos h.pos.le (sub_nonpos.2 (slopesLe_zero.1 s X b l l'))

end

variable [World W] {e : SitedFieldEmbedding W K} (h : Similar e r) {Y' Y : W.Sub ι}
include h

theorem rk_step_le (q : IsSubbundlePair Y' Y) : rk (step (e Y') (e Y) (r * a)) ≤ rk (step Y' Y a) := by
  obtain ⟨X, b, l, l', x, k⟩ := h.exists_step q a
  have := le_h0 (h.isSubbundlePair_map₂ q) (h.bdl_iff.2 (bundle_step q a)) (e.mono (le_step q a)) (e.mono (step_le q a)) (-(r * a))
  rw [k, h.ht_eq q.1, h.ht_eq (bundle_step q a), e.rk_eq, e.rk_eq] at this
  rw [← x, e.rk_eq]
  exact rk_mono (le_step_of_max q b l l' (le_of_mul_le_mul_left (by rw [h0_step q]; linarith) h.pos))

theorem le_hull (p : 0 ≤ a) : hull a Y ≤ hull a (e Y) := RiemannRochFamily.le_hull fun _ n => by
  obtain ⟨X, rfl⟩ := h.const n
  simpa using hull_le p (h.neutral_iff.1 n)

variable {c ε : ℝ} {m : ℕ} (one : r * c = 1) (P : Stage W c ε m)

def stage : Stage K 1 ε m where
  __ := P
  R := e P.R
  isBundle_R := h.bdl_iff.2 P.isBundle_R
  on_R := e.on_iff.2 P.on_R
  slopes_R := by simpa [← mul_assoc, one] using h.slopesLe (isSubbundlePair_top P.isBundle_R) P.slopes_R
  I i := e (P.I i)
  isBundle_I i := h.bdl_iff.2 (P.isBundle_I i)
  on_I i := e.on_iff.2 (P.on_I i)
  slopes_I i := by simpa [← mul_assoc, one] using h.slopesLe (isSubbundlePair_top (P.isBundle_I i)) (P.slopes_I i)
  ht_I i := by have := h.pos; grw [h.ht_eq (P.isBundle_I i), P.ht_I i, ← mul_assoc, one]
  alike i j := (P.alike i j).imp fun g h => ⟨h.1, by rw [← e.map_perm, h.2]⟩
  block d l := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (le_trans (by positivity) P.le_s)) (P.block d l)
    simpa [← mul_assoc, one] using h.rk_step_le (a := c * (ε - d.card * P.D)) (isSubbundlePair_bot (Bdl.finsetInf (s := d) fun i _ => P.isBundle_I i))
  K₀ := e P.K₀
  neutral_K₀ := h.neutral_iff.2 P.neutral_K₀
  on_K₀ := e.on_iff.2 P.on_K₀
  rk_K₀ := by simpa using P.rk_K₀
  mul_excess_K0_le := by simpa using P.mul_excess_K0_le
  K i := e (P.K i)
  neutral_K i := h.neutral_iff.2 (P.neutral_K i)
  on_K i := e.on_iff.2 (P.on_K i)
  K₀_le i := e.mono (P.K₀_le i)
  K_ne_top i := by rw [← e.map_top, Ne, Emb.eq_iff]; exact P.K_ne_top i
  rk_K i := by simpa using P.rk_K i
  exc_K i := by rw [← Hom.map_sup, Emb.excess_hom_eq]; exact P.exc_K i
  le_hull := P.le_hull.trans (h.le_hull P.price_pos.le)
  le_hull_I i := by simpa using (P.le_hull_I i).trans (h.le_hull P.price_pos.le)

theorem resolves {A} (k : P.Resolves A) (a : Bdl A) : (h.stage one P).Resolves (e A) := fun g o => by
  simp only [← e.map_perm, e.on_iff] at o ⊢
  obtain ⟨B, X, b, on, d, l, n, r, x⟩ := k g o
  refine ⟨e B, e X, h.bdl_iff.2 b, fun S h => e.on_iff.2 (on S h), by rwa [Emb.dist_eq], by have := h.pos; grw [h.ht_eq b, h.ht_eq a, l],
    h.neutral_iff.2 n, ?_, ?_⟩
  · simpa [stage] using r
  · simpa only [stage, ← Hom.map_sup, Emb.excess_hom_eq] using x

end Similar

variable (K) in
structure Piece extends SubField K where
  const : Neutral ≤ toClass
  steps : toClass.HasSteps
  dense : toClass ≤ (toClass ⊓ Bdl).closure

namespace Piece
variable (F : Piece K)

def lin : Lin := F.toSubField.lin
instance : Tensor F.lin := inferInstanceAs (Tensor F.toSubField.lin)
instance : Complete F.lin := inferInstanceAs (Complete F.toSubField.lin)
def up : SitedFieldEmbedding F.lin K := F.incl

theorem up_mem (X : F.lin.Sub ι) : F.toSubField (F.up X) := F.incl_mem X
theorem exists_up {Y : K.Sub ι} (h : F.toSubField Y) : ∃ X, F.up X = Y := F.exists_incl h

instance : Degrees F.lin where
  divisors := ⟨Empty, ⊤, fun _ _ => trivial, 0, by simp⟩
  Bdl := Bdl.preimage F.up.toHom
  ht X := ht (F.up X)
  vol _ _ := 0
  dense X := by
    obtain ⟨Y, m, t⟩ := Class.closure_iff_seq.1 (F.dense (F.up_mem X))
    choose B e using fun n => F.exists_up (m n).1
    exact mem_closure_of_tendsto (f := B) (b := atTop) (F.up.isometry.tendsto_nhds_iff.2 (t.congr fun n => (e n).symm))
      (.of_forall fun n => show Bdl (F.up _) from e n ▸ (m n).2)
  closed c := (Degrees.closed c).preimage F.up.continuous
  ht_nonneg h := ht_nonneg h
  ht_top := by simp
  ht_prod h h' := by simpa using ht_prod h h'
  continuous_vol _ := continuous_const
  vol_zero _ := rfl
  vol_bot _ := rfl
  vol_add := by simp
  vol_prod := by simp
  vol_diagonal _ _ := rfl
  exact {_ _ _ _ f _ _ X} _ h := by have := ht_exact f (X := F.up X) h; simp; linarith

theorem similar : Similar F.up 1 :=
  ⟨one_pos, .rfl, fun _ => (one_mul _).symm, fun n => F.exists_up (F.const n), fun q a => F.exists_up (F.steps q (F.up_mem _) (F.up_mem _) a)⟩

theorem deg_eq (D : ι → F.lin.Div) (X : F.lin.Sub ι) : deg D X = deg (fun _ => 0) (F.up X) := by rw [deg, deg, vol_zero]; rfl
theorem up_tens (X : F.lin.Sub ι) (Y : F.lin.Sub κ) : F.up (X.tens Y) = (F.up X).tens (F.up Y) := by simp [tens]

instance : World F.lin where
  bdl_perm g X b := show Bdl (F.up _) from F.up.map_perm g X ▸ Invariant.bdl_perm g b
  ht_perm g X b := (congrArg ht (F.up.map_perm g X)).trans (ht_perm g b)
  vol_perm _ _ _ := rfl
  exists_packing ι _ _ := by
    obtain ⟨Φ, p, n⟩ := World.exists_packing (L := K) ι
    obtain ⟨Φ, rfl⟩ := F.similar.const n
    exact ⟨Φ, SubField.isPacking_of_emb _ p, F.similar.neutral_iff.1 n⟩
  deg_tens D E _ X Y x y b b' := by
    simpa only [deg_eq, up_tens, add_zero, Emb.rk_eq] using World.deg_tens (fun _ => 0) (fun _ => 0) (F.up.on_iff.2 x) (F.up.on_iff.2 y) b b'
  slopes_tens D E _ X' X Y' Y x' x y' y b' b c' c l l' := by
    obtain ⟨e, s⟩ := World.slopes_tens (fun _ => 0) (fun _ => 0) (F.up.on_iff.2 x') (F.up.on_iff.2 x) (F.up.on_iff.2 y') (F.up.on_iff.2 y)
      b' b c' c (F.up.mono l) (F.up.mono l')
    simp only [← up_tens, ← Hom.map_sup, add_zero] at e s
    exact ⟨by simpa only [deg_eq] using e, fun _ _ h k Z z low high => by
      simpa only [deg_eq, Emb.rk_eq, one_mul] using
        s _ _ (F.similar.slopesLe ⟨b', b, l⟩ h) (F.similar.slopesLe ⟨c', c, l'⟩ k) (F.up Z) z (F.up.mono low) (F.up.mono high)⟩

theorem linear {Z : Flow} {A : Z → F.lin.Sub Unit} (h : Family.Linear ⟨K, fun z => F.up (A z)⟩) : Family.Linear ⟨F.lin, A⟩ := by
  obtain ⟨b, r, u, high, ⟨a, p, low⟩, S, c, o, growth⟩ := h
  dsimp only at *
  refine ⟨b, by simpa using r, F.up.isometry.isUniformInducing.uniformContinuous_iff.2 u, high,
    ⟨a, p, fun z X x d => low z (F.up X) x (by simpa using d)⟩, S, c, fun z => F.up.on_iff.1 (o z),
    fun δ q => (growth δ q).imp fun C k _ s g z ξ R d x y m => ?_⟩
  obtain ⟨_, n, k⟩ := k s g z ξ R d x y m
  obtain ⟨E, rfl⟩ := F.similar.const n
  exact ⟨E, F.similar.neutral_iff.1 n, by simpa only [← F.up.map_perm, ← Hom.map_finsetSup, Emb.rk_eq, Emb.excess_hom_eq] using k⟩

end Piece
end GaussianFoundations.Points.Closed
