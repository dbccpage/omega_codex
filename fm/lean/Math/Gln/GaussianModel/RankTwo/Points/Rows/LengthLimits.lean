import Gln.GaussianModel.RankTwo.Points.Rows.IntegralMatrixAction
import Gln.GaussianModel.RankTwo.Points.Rows.DiscModule
import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Reduction
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Lin.Sub ValuedField Rows
open Maass.Reduction.ValuationRanks.Valuations (ord)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) {ι κ α : Type} [Finite ι] [Finite κ] {Θ k : ℝ}

theorem _root_.RankTwoForms.Points.Rows.exists_map_lat {K : Lin} [Tensor K] [ValuedField K] {Y : K.Mod ι} (h : Y ≤ ball 0) : ∃ R : K.Sub (ι ⊕ ι), (lat R).map .snd = Y := by
  obtain ⟨R, rfl⟩ := exists_image Y
  refine ⟨R, Lin.Sub.ext fun y => ?_⟩
  have := @h y
  simp only [mem_map_snd, mem_relImage, lat, ← ball_prod, Lin.Sub.Rel, Lin.Sub.mem_inf, Lin.Sub.mem_prod, Sum.elim_inl, Sum.elim_inr] at this ⊢
  grind

theorem eventually_lies : ∀ᶠ i in F.𝒰, 0 < ord (power W (F.p i) 1) (F.v i) := by_contra fun n => by
  obtain ⟨R, e⟩ := exists_map_lat (ball_le_ball zero_le_one : (ball 1 : F.K.Mod Unit) ≤ _)
  obtain ⟨R, _, rfl⟩ := F.limit.exists_lim R
  have := tendsto_nhds_unique_of_eventuallyEq (F.limit.tendsto_test_lim .snd R one_pos) (F.limit.tendsto_test_lim .snd R two_pos)
    ((F.𝒰.eventually_not.2 n).mono fun i h => by simp only [testAt, (not_lt.1 h).antisymm (ord_place_nonneg ..), zero_mul])
  norm_num [test, e, len_ball_ball] at this

variable (Θ) in
structure AtDepth where
  D : F.I → Depth W
  pos : 0 < Θ
  eq : ∀ᶠ i in F.𝒰, (D i).p = F.p i ∧ (D i).v = F.v i ∧ (D i).Θ = Θ

theorem nonempty_atDepth (p : 0 < Θ) : Nonempty (F.AtDepth Θ) :=
  let ⟨D, h⟩ := Eventually.choice (r := fun i (D : Depth W) => D.p = F.p i ∧ D.v = F.v i ∧ D.Θ = Θ)
    (F.eventually_lies.mono fun _ h => ⟨⟨_, _, _, h, p⟩, rfl, rfl, rfl⟩)
  ⟨D, p, h⟩

namespace AtDepth
variable {F} (T : F.AtDepth Θ)

def Tends (X : ∀ i, (T.D i).lin.Sub ι) (X' : (F.K.Red Θ).Sub ι) : Prop :=
  ∃ (μ ν : Type) (_ : Finite μ) (_ : Finite ν) (R : F.I → L.Sub μ) (_ : HasLim R) (f : Mat μ ι) (g : Mat μ ν),
    (∀ i, X i = ((T.D i).red (R i) ⊓ Lin.Sub.ker g).map f) ∧ X' = (redMod Θ (F.limit.lim R) ⊓ Lin.Sub.ker g).map f

theorem tends_red (R : F.I → L.Sub ι) [HasLim R] : T.Tends (fun i => (T.D i).red (R i)) (redMod Θ (F.limit.lim R)) :=
  have e {L : Lin} (X : L.Sub ι) : X = (X ⊓ Lin.Sub.ker (0 : Mat ι ι)).map 1 := by ext; simp
  ⟨ι, ι, _, _, R, ‹_›, 1, 0, fun _ => e _, e _⟩

namespace Tends
variable {T} {X Y : ∀ i, (T.D i).lin.Sub ι} {X' Y' : (F.K.Red Θ).Sub ι} {Z : ∀ i, (T.D i).lin.Sub κ} {Z' : (F.K.Red Θ).Sub κ}

theorem congr (h : T.Tends X X') (e : ∀ i, X i = Y i) (e' : X' = Y') : T.Tends Y Y' := funext e ▸ e' ▸ h

theorem top : T.Tends (fun _ => ⊤) (⊤ : Lin.Sub _ ι) := by simpa using T.tends_red fun _ => (⊤ : L.Sub ι)

theorem map (h : T.Tends X X') (u : Mat ι κ) : T.Tends (fun i => (X i).map u) (X'.map u) :=
  let ⟨_, _, _, _, R, r, f, g, a, b⟩ := h
  ⟨_, _, _, _, R, r, u.comp f, g, fun i => by simp only [a, Lin.Sub.map_map], by rw [b, Lin.Sub.map_map]⟩

theorem inf_ker (h : T.Tends X X') (u : Mat ι κ) : T.Tends (fun i => X i ⊓ Lin.Sub.ker u) (X' ⊓ Lin.Sub.ker u) := by
  obtain ⟨μ, _, _, _, R, r, f, g, a, b⟩ := h
  have e {L : Lin} (X : L.Sub μ) : (X ⊓ Lin.Sub.ker g).map f ⊓ Lin.Sub.ker u = (X ⊓ Lin.Sub.ker (g.pair (u.comp f))).map f := by
    rw [← map_inf_comap]; congr 1; ext; simp [funext_iff, and_assoc]
  exact ⟨_, _, _, _, R, r, _, _, fun i => (congrArg (· ⊓ _) (a i)).trans (e _), by rw [b, e]⟩

theorem prod (h : T.Tends X X') (k : T.Tends Z Z') : T.Tends (fun i => (X i).prod (Z i)) (X'.prod Z') := by
  obtain ⟨⟨μ, _, _, _, R, _, f, g, a, b⟩, ν, _, _, _, S, _, f', g', c, d⟩ := And.intro h k
  have e {L : Lin} (X : L.Sub μ) (Y : L.Sub ν) : X.prod Y ⊓ Lin.Sub.ker (g.prod g') = (X ⊓ Lin.Sub.ker g).prod (Y ⊓ Lin.Sub.ker g') := by
    ext; simp [funext_iff, and_and_and_comm]
  refine ⟨μ ⊕ ν, _, inferInstance, inferInstance, fun i => (R i).prod (S i), inferInstance, f.prod f', g.prod g', fun i => ?_, by simp [b, d, e, prod_map]⟩
  dsimp only; rw [a, c, Lax.map_prod, e, prod_map]

theorem comap (h : T.Tends X X') (u : Mat κ ι) : T.Tends (fun i => (X i).comap u) (X'.comap u) := by
  obtain ⟨m, e⟩ : ∃ m : Mat (κ ⊕ ι) ι, ∀ {L : Lin} (X : L.Sub ι), ((⊤ : L.Sub κ).prod X ⊓ Lin.Sub.ker m).map .fst = X.comap u :=
    ⟨u.comp .fst - .snd, fun _ => by ext; rw [mem_map_fst]; simp [Lin.Sub.Rel, sub_eq_zero]⟩
  exact (((top.prod h).inf_ker m).map .fst).congr (fun _ => e _) (e _)

theorem inf (h : T.Tends X X') (k : T.Tends Y Y') : T.Tends (fun i => X i ⊓ Y i) (X' ⊓ Y') := by
  have e {L : Lin} (X Y : L.Sub ι) : (X.prod Y).comap (.pair 1 1) = X ⊓ Y := by ext; simp
  exact ((h.prod k).comap _).congr (fun _ => e ..) (e ..)

theorem sup (h : T.Tends X X') (k : T.Tends Y Y') : T.Tends (fun i => X i ⊔ Y i) (X' ⊔ Y') := 
  ((h.prod k).map _).congr (fun _ => (Lin.Sub.sup_eq_map ..).symm) (Lin.Sub.sup_eq_map ..).symm

theorem finsetInf (s : Finset α) {X : ∀ i, α → (T.D i).lin.Sub ι} {X' : α → _} (h : ∀ a, T.Tends (X · a) (X' a)) : T.Tends (fun i => s.inf (X i)) (s.inf X') := by
  induction s using Finset.cons_induction with
  | empty => exact top
  | cons a s _ k => simpa only [Finset.inf_cons] using (h a).inf k

variable (κ) in
theorem pow {X : ∀ i, (T.D i).lin.Sub Unit} {X'} (h : T.Tends X X') : T.Tends (fun i => (X i).pow κ) (X'.pow κ) := by
  have := Fintype.ofFinite κ
  have e {L : Lin} (X : L.Sub Unit) : X.pow κ = Finset.univ.inf fun a : κ => X.comap (.pull fun _ => a) := by ext; simp
  simpa only [e] using finsetInf _ fun _ => h.comap _

theorem rk (h : T.Tends X X') : Tendsto (fun i => rk (X i)) F.𝒰 (𝓝 (rk X')) := by
  obtain ⟨μ, _, _, _, R, r, f, g, a, b⟩ := h
  have e {L : Lin} [Ranked L] (X : L.Sub μ) : GaussianFoundations.rk ((X ⊓ Lin.Sub.ker g).map f) = GaussianFoundations.rk (X.map (g.pair f)) - GaussianFoundations.rk (X.map g) := by
    have : X ⊓ Lin.Sub.ker (g.pair f) = X ⊓ Lin.Sub.ker g ⊓ Lin.Sub.ker f := by ext; simp [funext_iff, and_assoc]
    linarith [this ▸ rk_exact (g.pair f) X, rk_exact g X, rk_exact f (X ⊓ Lin.Sub.ker g)]
  simp only [a, b, e, ← test_eq_rk _ _ T.pos]
  refine ((F.limit.tendsto_test_lim _ R T.pos).sub (F.limit.tendsto_test_lim _ R T.pos)).congr' (T.eq.mono fun i h => ?_)
  simp only [← h.1, ← h.2.1, ← h.2.2, testAt_eq_redAt power_one_nonneg (T.D i).lies (T.D i).pos]

theorem exc (h : T.Tends X X') (k : T.Tends Y Y') : Tendsto (fun i => exc (X i) (Y i)) F.𝒰 (𝓝 (exc X' Y')) := (h.sup k).rk.sub k.rk

end Tends

theorem exists_ball (o : 0 ≤ k) : ∃ X ≤ fibMod Θ (ball k), T.Tends (fun i => (T.D i).ball k) X := by
  obtain ⟨Φ, -⟩ := Frame.exists_fresh (W := W) (Q := .N τ) Set.countable_empty
  let R (p : RayPrime) := (Φ.act fun i => ((p : ℕ) : Motives.Qbar) ^ (Width.N τ).len k i • 1).graph
  have a (p : RayPrime) := Powers.nat (R := IntegralAtPrime W p) p ((Width.N τ).short_len k)
  have e (D : Depth W) : (D.red (R D.p)).map .snd = D.ball k := by
    have := D.range_scalar Φ o
    rwa [Lin.Map.range, Lin.Map.image, relImage_top, Depth.scalar, Depth.acts, Φ.graph_modAt _ _ _ (.scalar (a _)), Width.scale_N, mul_one] at this
  have : HasLim fun i => R (T.D i).p := .of_on Set.countable_empty fun _ => Φ.on_scalar (a _).adm
  refine ⟨_, ?_, by simpa only [e] using (T.tends_red fun i => R (T.D i).p).map .snd⟩
  rw [← fibMod_lat, ← fibMod_map _ (lat_le_ball _)]
  refine Lax.mono _ ?_
  obtain rfl | p := o.eq_or_lt
  · exact map_le_ball _ (lat_le_ball _)
  refine le_of_len (by within) (nonpos_of_mul_nonpos_left (F.limit.test_lim_le (T.eq.mono fun i h => ?_)) (inv_pos.2 p))
  rw [← h.1, ← h.2.1, testAt_eq_redAt power_one_nonneg (T.D i).lies p]
  exact (congrArg GaussianFoundations.rk ((e ⟨_, _, _, (T.D i).lies, p⟩).trans (Depth.ball_eq_bot _ le_rfl))).trans_le (by simp)

theorem exists_pair {Y Z : F.K.Mod Unit} (y : Y ≤ ball 0) (z : Z ≤ ball 0) (o : 0 ≤ k) (l : twist k Y ≤ Z) : ∃ (Y' Z' : _) (S : Set Site), S.Countable ∧
    T.Tends Y' (fibMod Θ Y) ∧ T.Tends Z' (fibMod Θ Z) ∧ ∀ i, On S (Y' i) ∧ On S (Z' i) ∧
    ∀ {Q : Width τ} [Q.Linear] (Φ : Frame W Q), 0 < Q.scale → ((T.D i).scalar Φ (k / Q.scale)).image (Y' i) ≤ Z' i := by
  obtain ⟨⟨A, rfl⟩, B, rfl⟩ := And.intro (exists_map_lat y) (exists_map_lat z)
  obtain ⟨⟨A, a, rfl⟩, B, b, rfl⟩ := And.intro (F.limit.exists_lim A) (F.limit.exists_lim B)
  obtain ⟨⟨S, s, u⟩, S', s', v⟩ := And.intro a.out b.out
  obtain ⟨X, x, t⟩ := T.exists_ball o
  have t := ((T.tends_red B).map .snd).sup (((T.tends_red A).inf (t.pow _)).map .snd)
  have e : redMod Θ (F.limit.lim A) ⊓ X.pow _ ≤ fibMod Θ (twist k (lat (F.limit.lim A))) := by
    grw [x]; rw [← Lax.map_pow, ball_pow]
    obtain h | h := le_total k Θ
    · rw [twist_lat, inf_comm (sub _), fibMod_inf (ball_le_ball h) _ T.pos, inf_comm, fibMod_sub]
    · simp [(fibMod_eq_bot T.pos).2 (inf_le_of_left_le (ball_le_ball h))]
  rw [sup_of_le_left (by
    grw [e]; rw [← fibMod_lat, ← fibMod_map _ (lat_le_ball _), ← fibMod_map _ ((twist_le _ o).trans (lat_le_ball _)), ← Hom.map_map]; exact Lax.mono _ l)] at t
  simp only [fibMod_map _ (lat_le_ball _), fibMod_lat]
  have u (i) : On (S ∪ S') ((T.D i).red (A i)) := Motives.on_redAt (On.inl (u i))
  refine ⟨_, _, _, s.union s', (T.tends_red A).map _, t, fun i => ⟨Class.map _ (u i), Class.sup _ (Class.map _ (Motives.on_redAt (On.inr (v i))))
    (Class.map _ (Class.inf _ (u i) (Class.pow _ (by simp)))), fun Φ σ => le_sup_of_le_right (Lin.Map.image_le_iff.2 ?_)⟩⟩
  rintro _ ⟨x, m, rfl⟩
  refine Lin.Map.mem_preimage.2 ⟨_, ⟨(T.D i).scalar_mem Φ (t := k / _) m, mem_pow.2 fun j => ?_⟩, by simp; rfl⟩
  have := (T.D i).range_scalar Φ (div_nonneg o σ.le)
  rw [div_mul_cancel₀ _ σ.ne'] at this
  exact this.le (Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩)

end AtDepth
end RankTwoForms.Points.Far
