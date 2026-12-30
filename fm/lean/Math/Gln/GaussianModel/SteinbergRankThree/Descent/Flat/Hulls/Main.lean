import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.SectionBound
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hypotheses
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.HullAgreement

namespace SteinbergRankThree.Descent.Base

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter

variable {G : HaarGroup} {A : Base G} {F : A.Over} {D : F.SurfaceClass}

structure Over.Imitates (F : A.Over) (D : F.SurfaceClass) where
  𝓕 : Family F.V
  (N R B : ℕ → F.Ω.Sub Unit)
  mem (n) : F.v.const (N n) ∧ F.consts (R n) ∧ F.fns (B n) ∧ N n ≤ R n
  rational : 𝓕.Rational fun n => sys (N n) (B n)
  meets : (𝓕.proj fun n => sys (N n) (B n)) ⬝ D ≠ 0
  sparse : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Sparse F.fns (N n) (B n) (exc (N n) (B n) / exc (R n) (B n)) (ε * exc (N n) (B n))
  C : ℝ → ℝ
  pos {w} : 0 < w → 0 < C w
  bounded {w} : 0 < w → ∀ Λ ≥ 0, 𝓕.hullAt (fun n => sys (N n) (B n)) w Λ ≤ 𝓕.hullAt (fun n => sys (N n) (B n)) w (C w)
  few {w} : 0 < w → ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∀ L ∈ F.v.frames, L.width = 𝓕.unit n * w → ∀ᶠ α in thin G, letI κ := 𝓕.unit n ^ 2 / α.area
    (sys (R n) (B n) * F.v.pad L α).hull F.consts (2 * (C w * κ)) ≤ (sys (N n) (B n) * F.v.pad L α).hull F.v.const (C w * κ) + ε * κ

open Pads RankTwoForms.Nagata in
theorem imitates_of_square {K L : RankTwoForms.Ground} {e : K.Hom L} (q : Square F e) [Agrees q.low] [Agrees q.high] (d : (q.high.cl D).1 = 0)
    (h : Imitated e (q.high.cl D).2) : Nonempty (F.Imitates D) := by
  choose N R B mem eq using fun n => q.exists_preimage (h.N n) (h.R n) (h.A n)
  replace eq := h.mem.mono eq
  choose cN cR fB le using mem
  have t := h.large
  let X (n) := sys (N n) (F.incl.fn.emb (B n))
  have fB' (n) : F.V.field _ := F.incl.fn.field (fB n)
  have eX : ∀ᶠ n in 𝒩, sys (h.N n) (RankTwoForms.Fun.map e.emb (h.A n)) = image q.high (X n) := eq.mono fun n ⟨a, _, b⟩ => by
    rw [show image q.high (X n) = sys (q.high.emb (N n)) (q.high.emb _) from Sys.map_sys _ (F.V.le (cN n)) (fB' n), q.comm (fB n), a, b]
  have eP : ∀ᶠ n in 𝒩, sys (h.R n) (h.A n) = image q.low (sys (R n) (B n)) := eq.mono fun n ⟨_, a, b⟩ => by
    rw [show image q.low _ = sys (q.low.emb (R n)) (q.low.emb (B n)) from Sys.map_sys _ (A.V.le (cR n)) (fB n), a, b]
  have ranks : ∀ᶠ n in 𝒩, exc (N n) (F.incl.fn.emb (B n)) = exc (h.N n) (RankTwoForms.Fun.map e.emb (h.A n)) ∧ exc (R n) (B n) = exc (h.R n) (h.A n) :=
    eq.mono fun n ⟨a, r, b⟩ => by
      rw [← q.high.emb.exc_apply_apply (F.V.le (cN n)) (fB' n), ← q.low.emb.exc_apply_apply (A.V.le (cR n)) (fB n), q.comm (fB n), a, r, b]; simp
  have up (n) := F.incl.fn.emb.exc_apply_apply (A.V.le (cR n)) (fB n)
  have x : (family F.V t).Over X := by
    filter_upwards [ranks, h.full.rational.over] with n r o using Sys.over_sys.2 ⟨cN n, fB' n, r.1 ▸ (Sys.over_sys.1 o).2.2⟩
  have r : (family A.V t).Over fun n => sys (R n) (B n) := Eventually.mono x fun n x =>
    Sys.over_sys.2 ⟨cR n, fB n, up n ▸ (Sys.over_sys.1 x).2.2.trans_le (excess_mono₃ (le n) le_rfl)⟩
  have f := h.full.congr eX
  choose! C c b using fun w (z : 0 < w) => bounded_pad q.high t z x f
  refine ⟨family F.V t, N, fun n => F.incl.fn.emb (R n), fun n => F.incl.fn.emb (B n),
    fun n => ⟨cN n, (consts_iff F _).2 ⟨_, cR n, rfl⟩, ⟨_, fB n, rfl⟩, le n⟩, rational_of_image q.high t x f.rational, ?_, fun ε e0 => ?_,
    C, c _, fun z Λ l => hullAt_le_of_bounded x z (c _ z).le l (b _ z), fun z ε e0 => ?_⟩
  · obtain ⟨α, ne, k⟩ := h.meets
    rw [← q.high.dot_cl, proj_eq q.high t x f.rational (α := α) fun Y y => Varieties.cls_congr (𝓕 := fam L h.u) eX ▸ k Y y]
    simpa [RankTwoForms.Surf.dot, d] using ne
  · filter_upwards [h.sparse ε e0, ranks, eq] with n k ⟨r₁, r₂⟩ ⟨a, _, b⟩
    rwa [← q.sparse_iff (cN n) (fB n), up, r₁, r₂, a, b]
  refine (q.eventually_section_bound t r x z (c _ z).le e0 (b _ z) fun M m => (h.twist m).imp fun _ k => ⟨k.1, fun Λ l => ?_⟩).mono fun n k T m v => ?_
  · exact le_of_eq_of_le (iInf_congr fun _ => (fam K h.u).lim_congr (eP.mono fun n e => by simp only [e]))
      ((k.2 Λ l).trans_eq (iInf_congr fun _ => (fam L h.u).lim_congr (eX.mono fun n e => by simp only [e])))
  rw [show F.incl.sys (sys (R n) (B n)) = sys (F.incl.fn.emb (R n)) (F.incl.fn.emb (B n)) from Sys.map_sys _ (A.V.le (cR n)) (fB n)] at k
  simpa only [Level.thin_bot, one_div_mul_eq_div] using Surface.Var.eventually_pads.1 k T m (v.trans (mul_comm ..))

namespace Ruling

variable (ρ : A.self.Ruling) {T : RankTwoForms.Surf F.k} (c : ρ.surf.IsChange T F.incl.emb)

open Pads

noncomputable def square : Square F (K := ρ.ground) (L := ⟨F.k, T⟩) ⟨F.incl.emb, c⟩ :=
  ⟨ρ.same A.self.id (.refl _), ρ.same F.incl c, ρ.same_emb A.self.id (.refl _) (g := F.incl) c c rfl⟩

include c in
theorem rawHull_le {N R B : F.Ω.Sub Unit} {s ε Λ : ℝ} (h : Sparse F.fns N B s ε) (s0 : 0 ≤ s) (n : F.v.const N) (r : F.consts R) (b : F.fns B)
    (le : N ≤ R) (l : 0 ≤ Λ) : rawHull F.v.const Λ N B ≤ s * rawHull F.consts Λ R B + ε * Λ :=
  (ρ.square c).rawHull_le h s0 n r b le l

theorem imitates (d : F.IsTrue D) (h : Imitated (K := ρ.ground) (F := ⟨F.k, T⟩) ⟨F.incl.emb, c⟩ ((ρ.same F.incl c).cl D).2) :
    Nonempty (F.Imitates D) :=
  have k {C : A.Over} (f : A.self.Hom C) {T} (c : ρ.surf.IsChange T f.emb) : Agrees (ρ.same f c) := inferInstance
  have : Agrees (ρ.square c).low := k A.self.id (.refl _)
  have : Agrees (ρ.square c).high := k F.incl c
  imitates_of_square (ρ.square c) (ρ.same_isTrue F.incl c d).1 h

end Ruling

end SteinbergRankThree.Descent.Base
