import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.BoundedSequences
import Gln.GaussianModel.RankTwo.SecondReduction.Series.BoundedFunctions

namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter ValuedField

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {Φ : HugePrime Q W} {θ C : ℝ} {R R' : Posn → Φ.Star.Mod ι} {T : Posn → Φ.Star.Mod κ}

theorem scale_one : ∀ᶠ _ in (hyperfilter ℕ : Filter ℕ), (0 : ℝ) < 1 := .of_forall fun _ => one_pos

theorem limMod_ball (p : 0 ≤ θ) : Φ.pow.limMod (fun _ => (ball θ : Φ.K.Mod ι)) = ball θ := by simpa using Φ.pow.limMod_ball (ι := ι) scale_one p

theorem limMod_sup_ball {M : ℕ → Φ.K.Mod ι} (l : ∀ n, M n ≤ ball 0) (p : 0 ≤ θ) : Φ.pow.limMod (fun n => M n ⊔ ball θ) = Φ.pow.limMod M ⊔ ball θ := by
  rw [Φ.pow.limMod_sup scale_one (.of_forall l) (.of_forall fun _ => ball_le_ball p), limMod_ball p]

namespace Exact

protected theorem ball (p : 0 ≤ θ) : Φ.Exact fun _ => (ball θ : Φ.Star.Mod ι) := ⟨∅, _, by simp, .ball p, fun _ _ => limMod_ball p⟩

protected theorem old {A : ℕ → L.Sub ι} (h : ∀ n, Bdl (A n) ∧ ht (A n) ≤ C) : Φ.Exact fun _ => lat (Φ.pow.lim fun n => Φ.old (A n)) :=
  let ⟨S, c, o⟩ := exists_on_family A; ⟨S, _, c, .old o h, fun _ _ => Φ.pow.limMod_lat scale_one _⟩

variable (r : Φ.Exact R)
include r

theorem le {u : Posn} (l : |u.1| ≤ 1) : R u ≤ ball 0 := let ⟨_, _, _, _, e⟩ := r; e u l ▸ Φ.pow.limMod_le_ball _

theorem congr (h : ∀ u : Posn, |u.1| ≤ 1 → R u = R' u) : Φ.Exact R' := let ⟨S, A, c, b, e⟩ := r; ⟨S, A, c, b, fun u l => (e u l).trans (h u l)⟩

theorem map (f : Mat ι κ) : Φ.Exact fun u => (R u).map f :=
  let ⟨S, _, c, b, e⟩ := r
  ⟨S, _, c, b.map f, fun u l => by rw [Φ.pow.limMod_map scale_one f (.of_forall fun n => (b.analytic n).le u), e u l]⟩

protected theorem move (g) : Φ.Exact fun u => move g (R u) :=
  let ⟨_, _, c, b, e⟩ := r; ⟨_, _, c.image g, b.move g, fun u l => by rw [Φ.pow.limMod_move scale_one, e u l]⟩

theorem exists_lies : ∃ S : Set Site, S.Countable ∧ ∀ u : Posn, |u.1| ≤ 1 → Lies S (R u) :=
  let ⟨S, _, c, b, e⟩ := r; ⟨S, c, fun u l => e u l ▸ Φ.pow.lies_limMod scale_one fun n => (b.analytic n).lies u⟩

theorem prod (t : Φ.Exact T) : Φ.Exact fun u => (R u).prod (T u) :=
  let ⟨_, _, c, b, e⟩ := r; let ⟨_, _, c', b', e'⟩ := t
  ⟨_, _, c.union c', (b.mono Set.subset_union_left).prod (b'.mono Set.subset_union_right), fun u l => by rw [Φ.pow.limMod_prod scale_one, e u l, e' u l]⟩

theorem sup (t : Φ.Exact R') : Φ.Exact fun u => R u ⊔ R' u := by simpa only [Lin.Sub.sup_eq_map] using (r.prod t).map _

theorem inf_comap (t : Φ.Exact T) (f : Mat ι κ) (p : 0 ≤ θ) : Φ.Exact fun u => R u ⊓ (T u ⊔ ball θ).comap f := by
  obtain ⟨_, A, c, b, e⟩ := id r; obtain ⟨_, B, c', b', e'⟩ := t
  refine ⟨_, _, c.union c', (b.mono Set.subset_union_left).inf_comap ((b'.mono Set.subset_union_right).sup (.ball p)) f fun _ _ => le_sup_right, fun u l => ?_⟩
  rw [Φ.pow.limMod_inf (s := θ) scale_one (.of_forall fun _ => by grw [mul_one, ← le_sup_right, ← ball_le_comap]),
    Φ.pow.limMod_comap (s := θ) scale_one f (by simp), limMod_sup_ball (fun n => (b'.analytic n).le u) p, e u l, e' u l, inf_comm _ (ball 0), ← inf_assoc,
    inf_eq_left.2 (r.le l)]

theorem inf (t : Φ.Exact R') (p : 0 ≤ θ) : Φ.Exact fun u => R u ⊓ (R' u ⊔ ball θ) := by simpa using r.inf_comap t 1 p

theorem comap (f : Mat κ ι) (p : 0 ≤ θ) : Φ.Exact fun u => ball 0 ⊓ (R u ⊔ ball θ).comap f := (Exact.ball le_rfl).inf_comap r f p

theorem inf_inter (t : Φ.Exact T) (f : α → Mat ι κ) (p : 0 ≤ θ) : Φ.Exact fun u => R u ⊓ inter fun a => (T u ⊔ ball θ).comap (f a) := by
  unfold inter
  induction @Finset.univ α (.ofFinite α) using Finset.cons_induction with
  | empty => simpa
  | cons a s _ h => exact (h.inf_comap t (f a) p).congr fun u _ => by rw [Finset.inf_cons]; ac_rfl

end RankTwoForms.Integers.HugePrime.Exact
