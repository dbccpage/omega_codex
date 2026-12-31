import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformConvergence
import Gln.GaussianModel.RankTwo.TameSystems.Limit.Defs
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Limits.Volumes

namespace Maass.Varieties.Printed.Limits.Sequence
open GaussianFoundations GaussianFoundations.Galois Filter Topology

variable {J : Type} {I : J → Type} {Ω : ∀ k, I k → Lin} [∀ k n, Tensor (Ω k n)] [∀ k n, Complete (Ω k n)] {S : Sequence Ω (Fin 2)}
  {X Y : ∀ k n, Sys (Ω k n)} {v Λ : ℝ}

variable (S) in
structure Converges (X : ∀ k n, Sys (Ω k n)) : Prop where
  rational : S.limit.Rational (glue X)
  term : ∀ᶠ k in S.𝒱, (S.term k).Rational (X k)
  tendsto (i) : Tendsto (fun k => (S.term k).deg (X k) i / S.u k) S.𝒱 (𝓝 (S.limit.deg (glue X) i))

theorem Converges.mul (x : S.Converges X) (y : S.Converges Y) : S.Converges (X * Y) where
  rational := x.rational.mul y.rational
  term := (x.term.and y.term).mono fun _ h => h.1.mul h.2
  tendsto i := by
    rw [show glue (X * Y) = glue X * glue Y from rfl, deg_mul x.rational y.rational]
    exact ((x.tendsto i).add (y.tendsto i)).congr' ((x.term.and y.term).mono fun _ h => by simp only [Pi.mul_apply X, deg_mul h.1 h.2, add_div])

theorem Converges.tame (x : S.Converges X) : S.Tame X :=
  (eventually_all.2 fun i => eventually_gt_atTop (S.limit.deg (glue X) i)).exists.imp fun _ c =>
    x.term.and (eventually_all.2 fun i => ((x.tendsto i).eventually_le_const (c i)).mono fun k => (div_le_iff₀ (S.pos k)).1)

theorem le_hull_of_terms (x : S.limit.Over (glue X)) (l : 0 ≤ Λ) (h : ∀ᶠ k in S.𝒱, v * S.u k ^ 2 ≤ (S.term k).hull (X k) (Λ * S.u k ^ 2)) :
    v ≤ S.limit.hull (glue X) Λ := by
  have t : Tendsto (fun (η : ℝ) (_ : Fin 2) => η) (𝓝[>] 0) (𝓝[{a | ∀ i, 0 < a i}] 0) :=
    (continuous_pi fun _ => continuous_id).continuousWithinAt.tendsto_nhdsWithin fun _ p _ => p
  refine ge_of_tendsto ((tendsto_hullAt x l).comp t) (eventually_mem_nhdsWithin.mono fun η p => ge_of_tendsto (tendsto_hullAt_limit x l p) ?_)
  filter_upwards [h, over_limit.1 x] with k h o
  have := S.pos k
  exact (le_div_iff₀ (by positivity)).2 (h.trans (hull_le_hullAt o (fun _ => mul_pos this p) (by positivity)))

theorem Converges.le_vol (x : S.Converges X) (h : ∀ᶠ k in S.𝒱, v * S.u k ^ 2 ≤ (S.term k).vol ((S.term k).cls (X k))) :
    v ≤ S.limit.vol (S.limit.cls (glue X)) := by
  obtain n | p := le_or_gt v 0
  · exact n.trans (Nef.cls _).vol_nonneg
  obtain ⟨C, c0, c⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_gt_atTop (S.limit.deg (glue X) i))).exists
  refine Degree.le_of_small (fun ε => S.limit.vol (S.limit.cls (glue X)) + ε * (ε + S.limit.dot S.limit.rulings (S.limit.cls (glue X)) + 2)) fun ε e => ?_
  obtain ⟨δ, d0, _, -, all⟩ := Limit.exists_power c0 e
  obtain ⟨τ, t0, small⟩ := ((eventually_ge_atTop 0).and (x.rational.tendsto_tail.eventually_lt_const d0)).exists
  obtain ⟨_, m, t, -, m0, t1, t2, all⟩ := (all τ t0).exists
  choose V box using fun k => (S.term k).exists_box (a := fun _ => t * S.u k) fun _ => mul_nonneg t1 (S.pos k).le
  have b : S.limit.Box (glue V) fun _ => t := box_limit (.of_forall box) fun _ => by simp [(S.pos _).ne']
  have r := b.even.rational.mul (x.rational.pow m)
  have lo : m ^ 2 * (v - ε) ≤ S.limit.hull (glue V * glue X ^ m) (m ^ 2 * v) := by
    refine le_hull_of_terms (X := fun k => V k * X k ^ m) r.over (by positivity) ?_
    filter_upwards [h, x.term, eventually_all.2 fun i => (x.tendsto i).eventually_le_const (c i),
      (tendsto_finsetSum .univ fun i _ => (x.tendsto i).sub (tendsto_tilt x.rational.over i t0)).eventually_le_const small] with k h y deg tail
    have u := S.pos k
    simp only [← sub_div, ← Finset.sum_div, div_le_iff₀ u] at deg tail
    simpa only [mul_assoc, sub_mul] using all _ _ _ _ _ _ u _ (by positivity) y deg tail (box k) h
  have hi := hull_pow_le r (Λ := m ^ 2 * v) (by positivity)
  rw [volume_eq_vol (.cls _)] at hi
  replace hi := hi.trans (mul_le_mul_of_nonneg_right ((Nef.cls _).vol_mono
    (Nef.smul m.cast_nonneg ((Nef.smul e.le S.limit.nef_rulings).add (.cls (glue X)))) (by
      rw [cls_mul b.even.rational (x.rational.pow m), cls_pow x.rational, b.cls_eq, ← Finset.smul_sum, smul_add, smul_smul]
      exact add_le_add (smul_le_smul_of_nonneg_right (by linarith) S.limit.nef_rulings.nonneg) le_rfl)) (by positivity))
  simp [vol_eq_dot, dot_comm (S.limit.cls _) S.limit.rulings] at hi ⊢
  have q : 0 < m ^ 2 * v := by positivity
  refine le_of_mul_le_mul_left ?_ (show 0 < m ^ 4 * v by positivity)
  linarith [sq_nonneg (S.limit.hull (glue V * glue X ^ m) (m ^ 2 * v) - m ^ 2 * v), mul_le_mul_of_nonneg_left lo q.le]

theorem Converges.tendsto_vol (x : S.Converges X) :
    Tendsto (fun k => (S.term k).vol ((S.term k).cls (X k)) / S.u k ^ 2) S.𝒱 (𝓝 (S.limit.vol (S.limit.cls (glue X)))) := by
  refine tendsto_order.2 ⟨fun v l => ?_, fun v l => ?_⟩ <;> by_contra n <;> replace n := Ultrafilter.eventually_not.2 n
  · refine l.not_ge ((Terms.cls x.tame).vol_le fun ε e => n.mono fun k h => ?_)
    exact (div_le_iff₀ (pow_pos (S.pos k) 2)).1 (by linarith)
  · exact l.not_ge (x.le_vol (n.mono fun k h => (le_div_iff₀ (pow_pos (S.pos k) 2)).1 (not_lt.1 h)))

theorem Converges.tendsto_dot (x : S.Converges X) (y : S.Converges Y) :
    Tendsto (fun k => (S.term k).dot ((S.term k).cls (X k)) ((S.term k).cls (Y k)) / S.u k ^ 2) S.𝒱 (𝓝 (S.limit.dot (S.limit.cls (glue X)) (S.limit.cls (glue Y)))) := by
  refine Tendsto.mono_right ((((x.mul y).tendsto_vol.sub x.tendsto_vol).sub y.tendsto_vol).congr' ((x.term.and y.term).mono fun k h => ?_)) (congrArg _ ?_).le
  · simp only [Pi.mul_apply X, cls_mul h.1 h.2, vol_eq_dot, map_add, LinearMap.add_apply, dot_comm ((S.term k).cls (Y k)) ((S.term k).cls (X k))]; ring
  · rw [show glue (X * Y) = glue X * glue Y from rfl]
    simp only [cls_mul x.rational y.rational, vol_eq_dot, map_add, LinearMap.add_apply, dot_comm (S.limit.cls (glue Y)) (S.limit.cls (glue X))]; ring

end Maass.Varieties.Printed.Limits.Sequence

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y : ∀ n, Sys (Ω n)}
open Printed.Limits

variable (𝓕) in
def Limit.terms : Sequence (fun n (_ : ℕ) => Ω n) (Fin 2) := ⟨𝓕.𝒰, fun n => (𝓕.term n).family, 𝓕.unit, 𝓕.unit_pos⟩

omit [∀ n, Complete (Ω n)] in
theorem Limit.lim_terms (f : I → ℝ → ℝ) : ((terms 𝓕).limit.lim fun p => f p.1 ((terms 𝓕).limit.unit p)) = 𝓕.lim fun n => f n (𝓕.unit n) :=
  congrArg Filter.lim (Filter.ext fun s => by
    change (∀ᶠ n in 𝓕.𝒰, ∀ᶠ _ : ℕ in hyperfilter ℕ, f n (𝓕.unit n * 1) ∈ s) ↔ ∀ᶠ n in 𝓕.𝒰, f n (𝓕.unit n) ∈ s
    simp)

theorem Converges.terms (x : 𝓕.Converges X) : (Limit.terms 𝓕).Converges fun n _ => X n := by
  have e : (Limit.terms 𝓕).limit.tilt (glue fun n _ => X n) = 𝓕.tilt X := funext₂ fun i Λ => Limit.lim_terms fun n u => ((𝓕.term n).height i).tilt (X n) (Λ * u) / u
  exact ⟨⟨Sequence.over_limit.2 (x.term.mono fun _ h => h.over), e ▸ x.rational.bdd⟩, x.term, fun i => by rw [deg, e]; exact x.tendsto i⟩

theorem Converges.tendsto_vol (x : 𝓕.Converges X) :
    Tendsto (fun n => letI 𝓖 := (𝓕.term n).family; 𝓖.vol (𝓖.cls fun _ => X n) / 𝓕.unit n ^ 2) 𝓕.𝒰 (𝓝 (𝓕.vol (𝓕.cls X))) := by
  have e (m : ℕ) : (Limit.terms 𝓕).limit.hullAt (glue (fun n _ => X n) ^ m) = 𝓕.hullAt (X ^ m) := funext₂ fun a Λ =>
    Limit.lim_terms (𝓕 := 𝓕) fun n u => (𝓕.term n).hull (X n ^ m) (fun i => a i * u) (Λ * u ^ Fintype.card (Fin 2)) / u ^ Fintype.card (Fin 2)
  have v := hasVolume x.terms.rational
  simp only [HasVolume, e] at v
  rw [← volume_eq_vol (.cls X), Cycles.volume_unique (hasVolume x.rational) v, volume_eq_vol (.cls _)]
  exact x.terms.tendsto_vol

theorem Converges.mul (x : 𝓕.Converges X) (y : 𝓕.Converges Y) : 𝓕.Converges (X * Y) where
  rational := x.rational.mul y.rational
  term := (x.term.and y.term).mono fun _ h => h.1.mul h.2
  tendsto i := deg_mul x.rational y.rational i ▸ ((x.tendsto i).add (y.tendsto i)).congr'
    ((x.term.and y.term).mono fun _ h => by simp only [← add_div, ← deg_mul h.1 h.2]; rfl)

theorem Converges.tendsto_dot (x : 𝓕.Converges X) (y : 𝓕.Converges Y) :
    Tendsto (fun n => letI 𝓖 := (𝓕.term n).family; 𝓖.dot (𝓖.cls fun _ => X n) (𝓖.cls fun _ => Y n) / 𝓕.unit n ^ 2) 𝓕.𝒰
      (𝓝 (𝓕.dot (𝓕.cls X) (𝓕.cls Y))) := by
  refine Tendsto.mono_right ((((x.mul y).tendsto_vol.sub x.tendsto_vol).sub y.tendsto_vol).congr' ((x.term.and y.term).mono fun n h => ?_)) (congrArg _ ?_).le
  · simp only [show ((𝓕.term n).family.cls fun _ => (X * Y) n) = _ from cls_mul h.1 h.2, vol_eq_dot, map_add, LinearMap.add_apply,
      dot_comm ((𝓕.term n).family.cls fun _ => Y n) ((𝓕.term n).family.cls fun _ => X n)]; ring
  · simp only [cls_mul x.rational y.rational, vol_eq_dot, map_add, LinearMap.add_apply, dot_comm (𝓕.cls Y) (𝓕.cls X)]; ring

end
end Maass.Varieties
