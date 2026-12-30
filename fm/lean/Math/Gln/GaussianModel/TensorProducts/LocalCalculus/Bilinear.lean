import Gln.GaussianModel.TensorProducts.LocalCalculus.Values

noncomputable section
namespace GaussianTensorProducts.Evals
open Grand.Limit Finset Theory Values

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι : Type} {R : ι → ℝ} {𝒯 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)}
  {U W W' V V' B B' ϑ : ι → P → ℝ} {a : ι → ℝ} {X X' : ι → Loc P} {G : ι → Set P} {y y' : ι → Cls P}

theorem neg_right : Evals R G B X W y → Evals R G B X (fun i p => -W i p) fun i => -y i
  | ⟨_, _, _, p, t, m, k, e⟩ => ⟨_, _, _, ⟨p.1.neg, p.2.neg, under_le p.3 (by simp), p.4.of_le (by grind)⟩, t, m.neg, by simpa, e.neg.congr fun _ => by
    simp only [ev_apply, neg_neg]; ring⟩

theorem big_mul (h : Evals R G B X W y) (b : Bounded R a) : Evals R G B X (fun i p => big (a i) * W i p) fun i => (big (a i) : ℂ) • y i := by
  obtain ⟨V, ϑ, Y, p, t, m, k, e⟩ := h
  obtain ⟨x, z⟩ := scale_test t.test b
  have v : Void R G _ ϑ := ⟨fun i => (t.1.step i).sub (x.step i), _, t.2.slim, .refl, z⟩
  refine ⟨_, _, _, ⟨p.1.const_mul b.big, p.2.const_mul b.big, under_iff.2 ((under_iff.1 p.3).const_mul b.big),
    p.4.mono ((Below.refl.const_mul b.big).congr fun _ _ _ => mul_sub ..)⟩,
    ⟨solid_scale t.1 b, x, ((t.3.add v).mono (Below.refl.const_mul b.big)).congr fun _ => by ring⟩, (m.const_mul b.big).trans (Below.refl.of_le fun i p g => ?_),
    fun i p g => ?_, (e.smul b.big.ofReal).congr fun i => by simp only [ev_apply, ← mul_neg, eval_scale (t.1.step i), smul_sub]⟩
  · exact (abs_of_nonneg (t.2.slim.nonneg i p g)).trans_le (le_mul_of_one_le_left (t.2.slim.nonneg i p g) (one_le_big _))
  rw [abs_mul, abs_of_pos (big_pos _)]; exact mul_le_mul_of_nonneg_left (k i p g) (big_pos _).le

section
variable (x : 𝒯.IsTest ϑ X) (l : 𝒯.Below W ϑ) (l' : 𝒯.Below W' ϑ)
include x

theorem sum_right {W : ∀ i, A i → P → ℝ} {y : ∀ i, A i → Cls P} (b : Bounded R fun i => (#(s i) : ℝ)) (l : (𝒯.terms s).Below (fun x => W x.1 x.2) fun x => ϑ x.1)
    (h : Evals (fun x : Σ i, s i => R x.1) (fun x => 𝒯.good x.1) (fun x => B x.1) (fun x => X x.1) (fun x => W x.1 x.2) fun x => y x.1 x.2) :
    Evals R 𝒯.good B X (fun i p => ∑ a ∈ s i, W i a p) fun i => ∑ a ∈ s i, y i a := by
  replace x : (all R 𝒯.good).IsTest ϑ X := x.full
  replace l : ((all R 𝒯.good).terms s).Below (fun x => W x.1 x.2) fun x => ϑ x.1 := l
  obtain ⟨V, p, m⟩ := h.exists_part
  obtain ⟨V, rfl⟩ := exists_terms V
  have z := x.slim.nonneg
  have pos (i p) : 0 ≤ ∑ a ∈ s i, |V i a p| := by positivity
  obtain ⟨Y, t⟩ := exists_agreesAtSmallHeights x (((slim (good (.sum_finset b p.2.abs)) pos).const_mul (.const 2) (by simp)).add x.slim)
    (((Below.sum_finset b (m.trans l).abs).const_mul (.const 2)).add .refl)
  have e := h.spec p ⟨t.1.comp Sigma.fst, t.2.comp Sigma.fst, t.3.comp Sigma.fst⟩ m fun x p g => by
    linarith [z x.1 p g, pos x.1 p, single_le_sum (f := fun a => |V x.1 a p|) (by simp) x.2.2]
  refine ⟨_, _, _, ⟨.sum_finset b p.1, .sum_finset b p.2, under_sum b p.3, ?_⟩, t, (Below.sum_finset b l).trans (Below.refl.of_le fun i p g => ?_), fun i p g => ?_,
    .trans ?_ (ev_sum t.1 t.2 b p.2 p.3 fun i p g => le_add_of_nonneg_right (z i p g)).symm⟩
  · simp only [← sum_sub_distrib]; exact .sum_right x b (.sum_finset b (l.sub (m.trans l))) p.4
  · linarith [abs_of_nonneg (z i p g), pos i p]
  · linarith [z i p g, pos i p, abs_sum_le_sum_abs (V i · p) (s i)]
  simp only [← sum_sub_distrib]; exact .sum_finset b e

include l l'

theorem add_right (h : Evals R 𝒯.good B X W y) (k : Evals R 𝒯.good B X W' y') : Evals R 𝒯.good B X (fun i p => W i p + W' i p) fun i => y i + y' i := by
  obtain ⟨⟨V, p, m⟩, V', q, m'⟩ := And.intro h.exists_part k.exists_part
  obtain ⟨Y, t⟩ := exists_agreesAtSmallHeights (G := 𝒯.good) x.full (((slim_abs_of_good (good p.2)).add (slim_abs_of_good (good q.2))).add (slim_abs_of_good (p.1.add q.1)))
    (((m.trans l).abs.add (m'.trans l').abs).add (l.add l').abs)
  exact ⟨_, _, _, ⟨p.1.add q.1, p.2.add q.2, under_add p.3 q.3, (p.4.union q.4).of_le (by grind)⟩, t, Below.refl.of_le (by grind), by grind,
    (((h.spec p t m (by grind)).add (k.spec q t m' (by grind))).sub (ev_add t.1 t.2 p.2 q.2 p.3 q.3 (by simp))).congr fun _ => by ring⟩

theorem sub_right (h : Evals R 𝒯.good B X W y) (k : Evals R 𝒯.good B X W' y') : Evals R 𝒯.good B X (fun i p => W i p - W' i p) fun i => y i - y' i := by
  simpa only [sub_eq_add_neg] using add_right x l l'.neg h k.neg_right

protected theorem symm (h : Evals R 𝒯.good B X W y) (k : Evals R 𝒯.good B' X W' y') (b : Normed R V) (e : 𝒯.Near W V) (u : Under R V B)
    (b' : Normed R V') (e' : 𝒯.Near W' V') (u' : Under R V' B') : Err R 𝒯.good (fun i p => min |B i p| |B' i p|) fun i => cl (V' i) * y i - cl (V i) * y' i := by
  obtain ⟨Y, t⟩ := exists_agreesAtSmallHeights (G := 𝒯.good) x.full ((slim_abs_of_good (good b)).add (slim_abs_of_good (good b'))) ((l.near e.symm).abs.add (l'.near e'.symm).abs)
  have e₁ := (h.spec ⟨h.isGood, b, u, .of_idle x.step e⟩ t (Below.refl.near e.symm) (by simp)).inter (.cl b' u')
  have e₂ := (k.spec ⟨k.isGood, b', u', .of_idle x.step e'⟩ t (Below.refl.near e'.symm) (by simp)).inter (.cl b u)
  have e₃ := (ev_symm t.1 t.2 b b' (by simp) (by simp)).mono (B' := fun i p => min |B i p| |B' i p|) <| under_iff.2 <| below_min
    ((under_iff.1 (under_le u (by grind))).trans (below_of_le (by simp))) ((under_iff.1 (under_le u' (by grind))).trans (below_of_le (by simp)))
  simp only [min_comm |B' _ _|] at e₂
  exact ((e₁.sub e₂).add e₃).congr fun _ => by ring

theorem swap (h : Evals R 𝒯.good B (fun i => dv (W' i) * X i) W y) (b : Normed R V) (e : 𝒯.Near W V) (u : Under R V B)
    (b' : Normed R V') (e' : 𝒯.Near W' V') (u' : Under R V' B) : Evals R 𝒯.good B (fun i => dv (W i) * X i) W' y := by
  obtain ⟨⟨_, k, -⟩, _, k', -⟩ := And.intro (x.exists_evals l b e u) (x.exists_evals l' b' e' u')
  exact (k'.divisor_mul₃ b e).err (((k.symm x l l' k' b e u b' e' u').mono (under_le .refl (by simp))).symm.trans ((k.divisor_mul₃ b' e').unique h))

protected theorem mul (h : Evals R 𝒯.good B X W y) (k : Evals R 𝒯.good B' X' W' y') :
    Evals R 𝒯.good B' (fun i => dv (W i) * X i * X' i) W' fun i => y i * y' i := by
  replace x : (all R 𝒯.good).IsTest ϑ X := x.full
  obtain ⟨⟨V, p, m⟩, _, x', m'⟩ := And.intro h.exists_part k.exists_test
  obtain ⟨Y, t⟩ := exists_agreesAtSmallHeights x (((slim_abs_of_good (good p.2)).add (slim_abs_of_good p.1)).add (slim_abs_of_good k.isGood)) (((m.trans l).abs.add l.abs).add l'.abs)
  have key {V W} (v : Normed R V) (w : (all R 𝒯.good).Good W) (le) (z : Void R 𝒯.good Y fun i p => W i p - V i p) :=
    have d := add_increment_pos (w.sub (good v))
    have u := t.2.slim.min d
    (t.2.symm (add_increment_pos (good v)) t.2.step le).sub (t.2.null_mul d.good d.nonneg ((z.of_le (by grind)).null (t.2.mono u t.2.step (by simp))))
  have z := p.4.change (t.3.of_le (by grind))
  let η (i) := Loc.total (cut (V i) * Y i) - Loc.total (cut (fun p => -V i p) * Y i)
  have lift (i) : Poly.lift complexFunctionClass (η i) = ev (V i) (Y i) := map_sub ..
  have v : Void R 𝒯.good (fun i => poly (η i) - dv (W i) * Y i) W' := ⟨fun i => (Step.poly _).sub ((Step.dv _).mul (t.2.step i)), _, t.2.slim, Below.refl.of_le (by grind),
    ((key p.2 p.1 (by grind) z).sub (key p.2.neg p.1.neg (by grind) (z.of_le (by grind)))).congr fun i => by
      rw [derivative_congr (u := W i) (v := fun p => max (V i p) 0 + max (W i p - V i p) 0 - max (-V i p) 0 - max (-W i p - -V i p) 0) (by grind)]
      have (U : P → ℝ) : cut (fun p => max (U p) 0) = cut U := by ext p s; simp [cut, s.2.not_gt]
      simp only [η, map_sub, integ_apply, divisor_sub₂, divisor_add₂, this]; ring⟩
  refine ((k.mul_poly (η := η) (((t.1.integ (𝒮 := 𝒯) p.2).sub (t.1.integ p.2.neg)).congr fun _ => (map_sub poly ..).symm)
    ((supp_ev t.1 p.2 p.3).bdd.congr fun i => (lift i).symm)).void ?_).err (((h.spec p t m (by grind)).mul_supp k.supp).neg.congr fun i => by rw [lift]; ring)
  exact ((v.sub ((t.3.of_le (by grind)).mul (.dv x.slim p.1) l')).mul x' m').congr fun _ => by ring

end

theorem const_mul (h : Evals R G B X W y) (b : Bounded R a) : Evals R G B X (fun i p => a i * W i p) fun i => (a i : ℂ) • y i := by
  obtain ⟨_, x, m⟩ := h.exists_test
  have c := b.abs.add (.const 2)
  have e (i) : big (|a i| + 2 + a i) - big (|a i| + 2) = a i := by rw [big_eq (by grind), big_eq (by simp)]; ring
  exact (sub_right x (m.const_mul (c.add b).big) (m.const_mul c.big) (h.big_mul (c.add b)) (h.big_mul c)).congr (fun _ => rfl) (by simp [← sub_mul, e])
    fun i => by rw [← sub_smul, ← Complex.ofReal_sub, e]

end GaussianTensorProducts.Evals
