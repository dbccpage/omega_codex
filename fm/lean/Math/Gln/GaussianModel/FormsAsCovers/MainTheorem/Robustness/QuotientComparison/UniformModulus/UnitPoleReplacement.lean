import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.InfinitelyManyTerms

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Inner
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Maass Summit.Prime.Strong Set
open Robustness.Covers (Cvx)
variable {B : Ground} {P : Type} [Limit.Divisors P] {d m : ℕ} {X : Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : Y.C →ₒ B.E}
  {G S Ψ a o u v w : Deg H} {𝓩 : Set (Deg H)} {V θ ε : ℝ} {R : Inner Y H A} {R' : Inner Y' H A} {c : B.Cell tripleUltrafilter}

theorem broad_mul {w D E : P → ℝ} {s t} : Y.IsBroad w t → Limit.IsConvex D → E + w ≤ D → s ∈ Y.all.sec E → t * s ∈ Y.all.sec D := by
  rintro ⟨_, _, a, -, l, k⟩ c le m
  obtain ⟨x, chart, mem, -⟩ := Y.all.params a
  exact Model.Over.cancel chart a c fun i => mul_assoc _ t s ▸ Y.sec_le (fun p => by have := l p; have := le p; dsimp at *; linarith) (Y.all.mul (k _ (mem i)) m)

theorem Loses.effective {p : R.Poles h} {y} (k : R.Loses c m a u ε) (pole : p.Mem w y) (cu : Cvx u) (cv : Cvx (u + w - v)) (eff : X.Effective (u - v).1) : R.Loses c m a v ε := fun s j unit => by
  obtain ⟨t, inv, broad⟩ := eff Y
  have first : Joins a (a + u) ((fun _ => t) * s) := ⟨j.1, Cvx.add j.1 cu, fun q => by
    rw [add_sub_cancel_left]; exact broad_mul broad cu (by simp) (j.3 q)⟩
  have last := Poles.joins pole first.2
  have second : Joins (a + v) (a + u + w) fun _ => y.1 * t := ⟨j.2, last.2, fun _ =>
    broad.mem (show Cvx _ from cv.congr) (le_of_eq (by push_cast; abel)) (p.sec pole)⟩
  obtain ⟨W, mem, left, -⟩ := p.inv pole first.2
  have e : R.act a (a + u) ((fun _ => t) * s) = W * ((R.act (a + v) (a + u + w) fun _ => y.1 * t) * R.act a (a + v) s) := by
    rw [R.mul j second, show (fun _ => y.1 * t) * s = (fun _ => y.1) * ((fun _ => t) * s) from funext fun _ => mul_assoc .., ← R.mul first last, ← Matrix.mul_assoc, left,
      R.mul first (.one first.2), one_mul]
  have rank b s : Mx.rk (R.on c m a b s) = Mx.rk (R.see c m (R.act a b s)) := (Weak.Action.rk_map R.hide _).symm
  refine (k _ first (by rw [map_mul]; exact (inv.map (Y.seq.comp (Pi.constRingHom ..))).mul unit)).trans ?_
  grw [rank, rank, e, see_matrix_mul c m mem (mul_mem (act_mem second) (act_mem j)), Mx.rk_mul_le_right, see_matrix_mul c m (act_mem (h := h) second) (act_mem j), Mx.rk_mul_le_right]

set_option maxHeartbeats 800000 in
theorem IsSlim.isThin (k : R'.IsSlim S Ψ V θ ε) (θ0 : 0 < θ) (cΨ : Cvx Ψ) (cG : Cvx G) (co : Cvx o) (le : Cvx (S - (G + o))) (c : B.Cell tripleUltrafilter) {π : R'.Poles h}
    (source : R.Source h f (R'.twist co).Loses) (len : ∀ a, Cvx a → R.length a = R'.length (a + o) ∧ R.n a ≤ R'.length (a + o) + 1)
    (grows : ∀ a v, Cvx a → Cvx v → R'.length a ≤ R'.length (a + v)) {r : ℕ} (r0 : 0 < r)
    (each : ∀ Z ∈ 𝓩, (∀ x ≥ (0 : ℝ), ∃ y, π.Mem (x • Z) y) ∧ X.Effective (r • (Ψ.1 - Z.1))) :
    R.IsThin h f G 𝓩 V (θ / 2) ε (R'.twist co).Loses := by
  have cZ {Z} (i : Z ∈ 𝓩) {t : ℝ} (p : 0 ≤ t) : Cvx (t • Z) := π.isConvex ((each Z i).1 t p).choose_spec
  have flat {Z} (i : Z ∈ 𝓩) {a b} {t : ℝ} (cv : Cvx a) (p : 0 ≤ t) (e : a + t • Z = b) : R'.length b = R'.length a := e ▸ Poles.length_add ((each Z i).1 t p).choose_spec c cv
  have cS : Cvx S := (le.add (cG.add co)).congr
  refine ⟨source, fun Z i a ⟨t, t0, cv, low⟩ => ?_, ?_⟩
  · obtain ⟨x, y⟩ := len a (cv.add (cZ i t0)).congr
    have := (flat i (b := a + o) (cv.add co) t0 (by module)).trans_le (k.length (cv.add co) (show Cvx _ from (le.add low).congr)).1
    exact ⟨x.trans_le this, by linarith only [this, y]⟩
  filter_upwards [k.loses, (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos θ0)).eventually_ge_atTop r] with m loses deep Z i a ⟨t, t0, cb, low⟩ v cv short
  have ca : Cvx a := (cb.add (cZ i t0)).congr
  obtain ⟨b, e, cb, low⟩ : ∃ b, b + t • Z = a + o ∧ Cvx b ∧ Cvx (S - b) := ⟨_, by module, cb.add co, (le.add low).congr⟩
  have rest : Cvx (θ • S + (θ / 2 * m) • Z - v) := (short.add (((le.add co).add cS).smul (half_pos θ0).le)).congr
  have x0 := r.cast_nonneg.trans deep
  obtain ⟨n, above, below⟩ : ∃ n : ℕ, θ / 2 * m ≤ n * r ∧ n * r ≤ θ * m := have z := (Nat.cast_pos (α := ℝ)).2 r0
    ⟨_, (div_le_iff₀ z).1 (Nat.le_ceil _), by grw [(Nat.ceil_lt_add_one (div_nonneg x0 z.le)).le, add_one_mul, div_mul_cancel₀ _ z.ne']; linarith only [deep]⟩
  refine ⟨?_, fun {_} U s j unit => ?_⟩
  · rw [(len _ ca).1, (len _ (ca.add cv)).1, flat i cb t0 e]
    exact ((grows _ _ ((ca.add cv).add co) rest).trans (flat i (cb.add (cS.smul θ0.le)) (add_nonneg t0 x0) (by rw [add_right_comm a, ← e]; module)).le).trans (k.length cb low).2
  obtain ⟨poles, eff⟩ := each Z i
  have join {b} (cb : Cvx b) : Joins b (b + v) s := ⟨cb, cb.add cv, fun n => by simpa only [add_sub_cancel_left] using j.3 n⟩
  have := (loses U.cell (U.diffuse m).rank b cb low).effective (v := v) (poles _ x0).choose_spec ((cS.add (cΨ.smul m.cast_nonneg)).smul θ0.le).congr
    (rest.add (cΨ.smul (mul_nonneg θ0.le m.cast_nonneg))).congr (((Model.Effective.sum (s := .range n) fun _ _ => eff).add (.of_convex
      ((rest.add (cZ i (sub_nonneg.2 above))).add (cΨ.smul (sub_nonneg.2 below))))).mono
        (le_of_eq (by rw [Finset.sum_const, Finset.card_range]; push_cast; module))) s (join cb) unit
  rw [← Poles.rk_on (poles t t0).choose_spec (join cb) (join (cb.add (cZ i t0))), ← flat i cb t0 rfl, e, add_right_comm] at this
  exact this

end FormsAsCovers.Summit.Prime.Inner
