import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.GridInterpolation
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.AffineApproximation
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.Powers

noncomputable section

namespace SteinbergRankThree.Rotations
open Maass Half Lam Filter Set IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {𝕜 : Coef} {p w : Hs} {ρ n j J : ℕ} {η s t : ℝ} {q : Quad}

def linForm (j : ℕ) (w : Hs) : Cl := coord w (0 : Fin 2) + j * coord w (1 : Fin 2)

variable (p ρ j w q) in
def moved (k : Fin 2) : Cl := coord w k - coord p k + ℓ ^ (ρ + 2) * (ℓ ^ ρ * (q.val (.inl k) + linForm j w * q.val (.inr k)))

variable (p ρ j w q) in
def movedPair : Quad := ⟨Sum.elim (moved p p ρ j q) (moved p w ρ j q)⟩

@[fun_prop] theorem isFn_linForm : IsFn 𝕜 (linForm j) := by unfold linForm; is_fn

theorem isFn_movedPair (h : 𝕜.Has p) : IsFn 𝕜 fun z : Hs × Quad => movedPair p z.1 ρ j z.2 := by
  have v (k) : IsFn 𝕜 fun z : Hs × Quad => z.2.val k := (isFn_coord (P := Quad) k).comp isFn_snd
  have a {f : Hs × Quad → Hs} (m : IsFn 𝕜 f) (k) : IsFn 𝕜 fun z => moved p (f z) ρ j z.2 k := ((((isFn_coord (P := Hs) k).comp m).sub (isFn_const (h k))).add <|
    ((isFn_natCast ℓ).pow (ρ + 2)).mul <| ((isFn_natCast ℓ).pow ρ).mul <| (v (.inl k)).add (((isFn_linForm (j := j)).comp m).mul (v (.inr k))) :)
  refine Quad.isFn ?_
  rintro (k | k); exacts [a (isFn_point h) k, a isFn_fst k]

theorem moved_le (hp : p ∈ region Hs ρ) (h : w ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2))) (hq : q ∈ region Quad 0) (k) :
    ‖moved p w ρ j q k‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (ρ + 2) := by
  have m := (mem_of_near hp h).1
  rw [Quad.mem_region] at hq
  have a : ‖linForm j w‖₊ ≤ ℓ ^ ρ := nnnorm_add_le_of_le (m 0) (by grw [nnnorm_mul, nnnorm_natCast_le_one, one_mul, m])
  have b : ‖q.val (.inl k) + linForm j w * q.val (.inr k)‖₊ ≤ ℓ ^ ρ :=
    nnnorm_add_le_of_le ((hq _).trans (one_le_pow₀ one_lt_ell.le)) (by grw [nnnorm_mul, a, hq, mul_one])
  refine nnnorm_add_le_of_le (h k) ?_
  simp only [nnnorm_mul, nnnorm_pow, nnnorm_ell]
  grw [b, ← mul_pow, inv_mul_cancel₀ ell_pos.ne', one_pow, mul_one]

theorem Quad.natCast_mem (b : _ → ℕ) : ⟨(b ·)⟩ ∈ region Quad 0 := Quad.mem_region.2 fun _ => nnnorm_natCast_le_one ..

theorem reach_node (hp : p ∈ region Hs ρ) (pos : 0 < η) (b : _ → ℕ) :
    Reach η 1 (jets (σ := σ) (p := p) (ρ := ρ) (expo (η / 2)) (movedPair p · ρ j ⟨(b ·)⟩) Trial.F) := by
  obtain ⟨𝕜, k⟩ := Jet.exists_has p
  have f := (isFn_movedPair (ρ := ρ) (j := j) k).comp (isFn_id.prodMk (isFn_point (y := Quad.mk (b ·)) fun j => natCast_mem _ (b j)))
  refine .limit k pos f fun ε e => ?_
  obtain ⟨δ, h⟩ := exists_unit_affine (fun k => Pi.single k.castSucc 1 + (ℓ ^ (ρ + 2) * ℓ ^ ρ : ℚ_[ℓ]) • ![(b (.inr k) : ℚ_[ℓ]), j * b (.inr k), b (.inl k)]) ρ
    (lt_min e (pow_pos (inv_pos.2 ell_pos) (ρ + 2)))
  replace h (w) (m : w ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2))) (k) :
      ‖moved p w ρ j ⟨(b ·)⟩ k - (coord (unitMat δ • w) k - coord p k)‖₊ ≤ ε ⊓ (ℓ : ℝ≥0)⁻¹ ^ (ρ + 2) := by
    rw [← nnnorm_neg]; convert h w (mem_of_near hp m) k using 2
    rw [map_add, map_smul, Hs.form_apply, Hs.form_apply, Fintype.sum_single_smul, Fin.sum_univ_three]
    simp [moved, linForm, Hs.coord_eq, Algebra.smul_def]; ring
  refine ⟨δ, fun w m k => ?_, fun x => Sum.rec (fun k => (h p mem_disc_self k).trans inf_le_left) fun k => (h _ x.near k).trans inf_le_left⟩
  simpa only [sub_sub_cancel] using nnnorm_sub_le_of_le (moved_le (j := j) hp m (Quad.natCast_mem b) k) ((h w m k).trans inf_le_right)

theorem coeff_scale {F : Quad → Cl} (h : IsFn ⊥ F) (x : Quad) (c : Cl) (α) :
    (taylor 0 fun y : Quad => F ⟨fun k => x.val k + c * y.val k⟩).coeff α = c ^ α.degree * (taylor x F).coeff α := by
  obtain ⟨𝕜, hx, hc⟩ := ((Coef.eventually_has x).and (Coef.eventually_mem c)).exists
  rw [(h.mono bot_le).map_taylor (𝕜 := 𝕜) (φ := fun y : Quad => ⟨fun k => x.val k + c * y.val k⟩)
    (Quad.isFn fun k => (isFn_const (hx k)).add ((isFn_const hc).mul (isFn_coord (P := Quad) k))) (MvPowerSeries.rescaleAlgHom fun _ => c) fun k => ?_]
  · simp [MvPowerSeries.rescaleAlgHom_apply, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum, -Fintype.prod_sum_type]
  · have := ((hasTaylor_const 0 (x.val k)).add (((isFn_coord (𝕜 := ⊥) (P := Quad) k).hasTaylor 0).smul c)).eq
    rw [taylor_coord] at this
    rw [MvPowerSeries.rescaleAlgHom, MvPowerSeries.substAlgHom_X]
    simp only [Quad.coord_eq] at this
    simp [taylorMap, this]

theorem reach_form (hp : p ∈ region Hs ρ) (pos : 0 < η) (l : t ≤ n * (η / 10)) (j) : Reach η ((n + 1) ^ 4) fun i : σ =>
    range fun α (x : Trial p ρ) => (linForm j x.w - linForm j p) ^ (Jet.exp α).degree * jetOf (expo t i) (.chart p (p, x.w)) x.F α := by
  obtain ⟨𝕜, k⟩ := Jet.exists_has p
  have g (x : Trial p ρ) : ∃ 𝕜, (fun q => x.F (movedPair p x.w ρ j q)) ∈ Sec 𝕜 (region Quad 0) 1 := by
    obtain ⟨𝕜, a, b⟩ := ((Coef.eventually_has p).and (Coef.eventually_has x.w)).exists
    have f := (x.isFn.mono bot_le).comp ((isFn_movedPair (ρ := ρ) (j := j) a).comp ((isFn_point b).prodMk isFn_id))
    refine ⟨𝕜, f, fun q m => x.le _ fun k => ?_⟩
    refine le_trans ?_ (inv_ell_pow_le (ρ + 1).le_succ)
    rw [show coord (0 : Quad) k = 0 from rfl, sub_zero]
    cases k; exacts [moved_le hp mem_disc_self m _, moved_le hp x.near m _]
  let c : Cl := (ℓ ^ (ρ + 2) * ℓ ^ ρ)⁻¹
  let L (w) (y : Quad) : Quad :=
    ⟨Sum.elim (fun k => c * (linForm j w * y.val (.inl k) - linForm j p * y.val (.inr k))) fun k => c * (y.val (.inr k) - y.val (.inl k))⟩
  have v (k) : IsFn 𝕜 fun z : Hs × Quad => z.2.val k := (isFn_coord (P := Quad) k).comp isFn_snd
  have hc : IsFn 𝕜 fun _ : Hs × Quad => c := isFn_const (inv_mem (mul_mem (pow_mem (natCast_mem ..) _) (pow_mem (natCast_mem ..) _)))
  have hL : IsFn 𝕜 fun z : Hs × Quad => L z.1 z.2 := Quad.isFn <| by
    have f := isFn_linForm (𝕜 := 𝕜) (j := j)
    rintro (a | a)
    exacts [(hc.mul (((f.comp isFn_fst).mul (v (.inl a))).sub ((f.comp (isFn_point k)).mul (v (.inr a)))) :), (hc.mul ((v (.inr a)).sub (v (.inl a))) :)]
  have e (w y) : movedPair p w ρ j (L w y) = ⟨fun k => (Quad.chart p (p, w)).val k + (linForm j w - linForm j p) * y.val k⟩ := by
    have : (ℓ : Cl) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : Nat.Prime ℓ).ne_zero
    ext (k | k) <;> simp only [movedPair, moved, L, c, Quad.chart, Sum.elim_inl, Sum.elim_inr, coord_inl, coord_inr] <;> field_simp <;> ring
  have r := Reach.grid (σ := σ) hp pos l g fun b => (reach_node hp pos b).pull (Φ := (movedPair p · ρ j)) hp (.expo _) (fun x => ⟨_, x.isFn⟩)
    (isFn_movedPair k) (Quad.natCast_mem b)
  rw [show (fun _ => 0) = (L · 0) by ext w (k | k) <;> simp [L]] at r
  replace r := r.pull hp (.expo t) (fun x => (g x).imp fun _ h => h.1) hL Quad.zero_mem
  unfold jets at r
  simp only [e, jetOf, coeff_scale (Trial.isFn _)] at r
  exact r

theorem reach_monomial (hp : p ∈ region Hs ρ) (pos : 0 < η) (l : t ≤ n * (η / 10)) (J0 : 0 < J) (hJ : t ≤ J * s) :
    Reach η (J * (n + 1) ^ 4) fun i : σ => {Λ | ∃ (a : Var Hs →₀ ℕ) (α : Var Quad →₀ ℕ), α.degree + expo s i ≤ a.degree ∧ a.degree < expo t i ∧
      Λ = fun x : Trial p ρ => monomialAt p a x.w * (taylor (.chart p (p, x.w)) x.F).coeff α} := by
  obtain ⟨𝕜, k⟩ := Jet.exists_has p
  have r := Reach.iUnion fun j : Fin J => reach_form (σ := σ) hp pos l j
  rw [Fintype.card_fin] at r
  obtain ⟨c, H⟩ := exists_powers J0
  have ev {f : Hs → Cl} (h : IsFn 𝕜 f) : ∀ᶠ b in atTop, Grows 𝕜 b (f · - f p) :=
    eventually_atTop.2 ((exists_grows (h.sub (h.comp (isFn_point k)))).imp fun _ h _ => h.mono le_rfl)
  obtain ⟨b, g, g'⟩ := ((ev (isFn_coord (1 : Fin 2))).and (eventually_all.2 fun j : Fin J => ev (isFn_linForm (j := j)))).exists
  refine .of_nearly hp fun M => ⟨_, r, 𝕜, fun i => c * expo s i + b * expo s i + b * expo t i, by ordinary, ?_⟩
  filter_upwards [scaledExponent_mono hJ, eventually_exponent_nat_mul J s] with i l e
  rintro _ ⟨a, α, h, h', rfl⟩
  rw [a.degree_eq_sum, Fin.sum_univ_two] at h h'
  obtain ⟨u, hu, H⟩ := H (expo s i) (a 0) (a 1) (by omega)
  refine ⟨Fin J × Fin (expo s i), inferInstance,
    fun m w => u m.1 m.2 * (coord w (1 : Fin 2) - coord p (1 : Fin 2)) ^ m.2.1 * (linForm m.1 w - linForm m.1 p) ^ (a 0 + a 1 - m.2 - α.degree), _,
    fun m => (((Grows.const (SubfieldClass.ratCast_mem ..) (hu ..)).mul (g.pow _)).mul ((g' _).pow _)).mono le_rfl (by gcongr <;> omega),
    fun m => ⟨m.1, ⟨α, by omega⟩, rfl⟩, fun x => ?_⟩
  refine (nnnorm_eq_zero.2 (sub_eq_zero.2 ?_)).trans_le zero_le
  simp only [monomialAt, Fin.prod_univ_two, Fintype.sum_prod_type, jetOf, Jet.exp]
  rw [H]; simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show α.degree ≤ a 0 + a 1 - m by omega)
  rw [hd, Nat.add_sub_cancel_left, linForm, linForm, add_sub_add_comm, ← mul_sub, pow_add]; ac_rfl

end SteinbergRankThree.Rotations
