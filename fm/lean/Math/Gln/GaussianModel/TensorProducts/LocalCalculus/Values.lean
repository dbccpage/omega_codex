import Gln.GaussianModel.TensorProducts.LocalCalculus.Additive

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Finset Theory Values

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ J : Type} {R : ι → ℝ} {𝒯 𝒮 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)}
  {u v U W W' V V' B B' ϑ ϑ' : ι → P → ℝ} {c : ι → ℂ} {a t : ι → ℝ} {X X' Y Y' : ι → Loc P} {S G G' : ι → Set P} {y y' : ι → Cls P}

namespace Values

variable (R G B X W V) in
structure Part : Prop where
  good : (all R G).Good W
  normed : Normed R V
  under : Under R V B
  rest : Void R G X fun i p => W i p - V i p

variable (R G X ϑ Y) in
structure AgreesAtSmallHeights : Prop where
  solid : (all R G).Solid Y
  test : (all R G).IsTest ϑ Y
  germ : Void R G (fun i => X i - Y i) ϑ

theorem exists_agreesAtSmallHeights (h : (all R G).IsTest ϑ X) (u : (all R G).Slim U) (l : (all R G).Below U ϑ) : ∃ Y, AgreesAtSmallHeights (R := R) (G := G) (X := X) (ϑ := U) (Y := Y) :=
  (exists_presentation_up_to_bounded_multiple h u l).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1.mono l⟩

theorem AgreesAtSmallHeights.congr_ev (h : AgreesAtSmallHeights R ϑ X Y G) (k : AgreesAtSmallHeights R ϑ' X Y' G) (v : Normed R V) (u : Under R V B) (l : ∀ i, ∀ p ∈ G i, |V i p| ≤ ϑ i p)
    (l' : ∀ i, ∀ p ∈ G i, |V i p| ≤ ϑ' i p) : Err R G B fun i => ev (V i) (Y i) - ev (V i) (Y' i) :=
  (err_ev (h.solid.sub k.solid) ((h.test.mono (slim_abs_of_good (good v)) h.test.step l).sub (k.test.mono (slim_abs_of_good (good v)) k.test.step l')) v u (by simp)
    (((k.germ.mono (Below.refl.of_le l')).sub (h.germ.mono (Below.refl.of_le l))).congr fun _ => by ring)).congr fun _ => map_sub ..

theorem exists_normed_truncation (g : (all R G).Good W) (m : Normed R U) (z : ∀ i p, 0 ≤ U i p) (u : Under R U B) :
    ∃ V, Normed R V ∧ Under R V B ∧ (all R G).Below V W ∧ (all R G).Below (fun i p => W i p - V i p) fun i p => max (|W i p| - U i p) 0 := by
  obtain ⟨V, v, e⟩ := g
  have k : (all R G).Near (fun i p => clip (U i p) (V i p)) fun i p => clip (U i p) (W i p) := Near.refl.max (e.symm.min .refl)
  exact ⟨fun i p => clip (U i p) (V i p), m.neg.max (v.normed.min m), under_le u fun i p => (abs_clip_le (z i p)).trans (le_abs_self _),
    (below_of_le fun i p _ => abs_clamp_le_abs (z i p)).near k, (Below.refl.of_le fun i p _ => (abs_sub_clamp (z i p)).le).near (Near.refl.sub k)⟩

theorem Part.beyond (h : Part R W V B X G) (l : ∀ i p, |V i p| ≤ U i p) : Void R G X fun i p => max (|W i p| - U i p) 0 :=
  h.rest.of_le fun i p => by have := l i p; grind

end Values

def Evals (R : ι → ℝ) (G : ι → Set P) (B : ι → P → ℝ) (X : ι → Loc P) (W : ι → P → ℝ) (y : ι → Cls P) : Prop :=
  ∃ V ϑ Y, Values.Part R W V B X G ∧ AgreesAtSmallHeights R ϑ X Y G ∧ (all R G).Below W ϑ ∧ (∀ i, ∀ p ∈ G i, |V i p| ≤ ϑ i p) ∧ Err R G B fun i => y i - ev (V i) (Y i)

theorem Values.Part.evals (h : Part R W V B X G) (k : AgreesAtSmallHeights R ϑ X Y G) (m : (all R G).Below W ϑ) (l : ∀ i, ∀ p ∈ G i, |V i p| ≤ ϑ i p) :
    Evals R G B X W fun i => ev (V i) (Y i) := ⟨_, _, _, h, k, m, l, .of_eq fun _ => sub_self _⟩

namespace Evals

theorem supp : Evals R G B X W y → Supp R B y | ⟨_, _, _, p, t, _, _, e⟩ => (e.supp.add (supp_ev t.solid p.normed p.under)).congr fun _ => sub_add_cancel ..
theorem bdd (h : Evals R G B X W y) : Bdd R y := h.supp.bdd
theorem isGood : Evals R G B X W y → (all R G).Good W | ⟨_, _, _, p, _⟩ => p.good
theorem exists_test : Evals R G B X W y → ∃ U, (all R G).IsTest U X ∧ (all R G).Below W U | ⟨_, _, _, _, t, m, _⟩ => (t.germ.mono m).exists_test t.test m

theorem err (h : Evals R G B X W y) (k : Err R G B fun i => y i - y' i) : Evals R G B X W y' := let ⟨_, _, _, p, t, m, l, e⟩ := h; ⟨_, _, _, p, t, m, l, k.symm.trans e⟩

theorem exists_part : Evals R G B X W y → ∃ V, Values.Part R W V B X G ∧ (all R G).Below V W
  | ⟨_, _, _, p, _⟩ => (exists_normed_truncation p.good p.normed.abs (by simp) (under_le p.under (by simp))).imp fun _ ⟨v, u, l, m⟩ =>
    ⟨⟨p.good, v, u, (p.beyond fun _ _ => le_rfl).mono m⟩, l⟩

theorem spec (h : Evals R G B X W y) (q : Values.Part R W V' B X G) (k : AgreesAtSmallHeights R ϑ' X Y' G) (b : (all R G).Below V' W) (l' : ∀ i, ∀ p ∈ G i, |V' i p| ≤ ϑ' i p) :
    Err R G B fun i => y i - ev (V' i) (Y' i) := by
  obtain ⟨V, ϑ, Y, p, t, m, l, e⟩ := h
  obtain ⟨U, x, top⟩ := t.germ.exists_test t.test .refl
  have d := p.normed.sub q.normed
  have u := under_iff.2 ((under_iff.1 p.under).sub (under_iff.1 q.under))
  obtain ⟨Z, z⟩ := exists_agreesAtSmallHeights x ((slim_abs_of_good (good q.normed)).add (slim_abs_of_good (good d))) (((b.trans m).abs.add ((Below.refl.of_le l).sub (b.trans m)).abs).trans top)
  have e₁ := t.congr_ev z p.normed p.under l (by grind)
  have e₂ := ev_add z.solid z.test q.normed d q.under u (by simp)
  have e₃ := err_ev z.solid z.test d u (by simp) (((q.rest.union (p.rest.mono Below.refl.neg)).of_le (by grind)).change (z.germ.of_le (by grind)))
  exact ((((e.add e₁).add e₂).add e₃).add (z.congr_ev k q.normed q.under (by simp) l')).congr fun i => by simp only [add_sub_cancel]; ring

theorem exists_agreesAtSmallHeights_and_err (h : Evals R G B X W y) (q : Values.Part R W V B X G) (b : (all R G).Below V W) :
    ∃ Y, AgreesAtSmallHeights R (fun i p => |V i p| + |W i p|) X Y G ∧ Err R G B fun i => y i - ev (V i) (Y i) :=
  let ⟨_, x, m⟩ := h.exists_test
  (exists_agreesAtSmallHeights x ((slim_abs_of_good (good q.normed)).add (slim_abs_of_good q.good)) ((b.trans m).abs.add m.abs)).imp fun _ t => ⟨t, h.spec q t b (by simp)⟩

theorem evals_of_part_of_tall_of_error (q : Values.Part R W V B X G) (t : AgreesAtSmallHeights R (fun i p => |V i p| + |W i p|) X Y G) (e : Err R G B fun i => y i - ev (V i) (Y i)) : Evals R G B X W y :=
  ⟨_, _, _, q, t, Below.refl.of_le (by simp), by simp, e⟩

theorem unique (h : Evals R G B X W y) (k : Evals R G B X W y') : Err R G B fun i => y i - y' i :=
  let ⟨_, q, b⟩ := h.exists_part; let ⟨_, t, e⟩ := h.exists_agreesAtSmallHeights_and_err q b; e.trans (k.spec q t b (by simp)).symm

theorem near (h : Evals R 𝒯.good B X W y) (e : 𝒯.Near W W') : Evals R 𝒯.good B X W' y :=
  let ⟨_, _, _, p, t, m, l⟩ := h
  have e : (all R 𝒯.good).Near W' W := Near.symm (𝒯 := 𝒯) e
  ⟨_, _, _, ⟨p.good.near e, p.normed, p.under, p.rest.mono (Below.refl.near (e.sub .refl))⟩, t, m.near e, l⟩

protected theorem congr (h : Evals R G B X W y) (x : ∀ i, X i = X' i) (w : ∀ i, ∀ p ∈ G i, W i p = W' i p) (e : ∀ i, y i = y' i) : Evals R G B X' W' y' :=
  funext x ▸ funext e ▸ near (𝒯 := all R G) h (.of_eq w)

theorem mono (h : Evals R G B X W y) (l : Under R B B') : Evals R G B' X W y :=
  let ⟨_, _, _, p, t, m, k, e⟩ := h; ⟨_, _, _, ⟨p.1, p.2, p.3.trans l, p.4⟩, t, m, k, e.mono l⟩

theorem shrink (h : Evals R G B X W y) (l : ∀ i, G' i ⊆ G i) : Evals R G' B X W y :=
  let ⟨_, _, _, p, t, m, k, e⟩ := h
  ⟨_, _, _, ⟨p.1.le (all_le l), p.2, p.3, p.4.shrink l⟩, ⟨t.1.le (all_le l), t.2.le (all_le l), t.3.shrink l⟩, m.shrink l, fun i p g => k i p (l i g), e.shrink l⟩

protected theorem comp (h : Evals R G B X W y) (e : κ → ι) :
    Evals (fun k => R (e k)) (fun k => G (e k)) (fun k => B (e k)) (fun k => X (e k)) (fun k => W (e k)) fun k => y (e k) :=
  let ⟨_, _, _, p, t, m, k, r⟩ := h
  ⟨_, _, _, ⟨p.1.comp e, p.2.comp e, p.3.comp e, p.4.comp e⟩, ⟨t.1.comp e, t.2.comp e, t.3.comp e⟩, m.comp e, fun _ => k _, r.comp e⟩

protected theorem conj (h : Evals R G B X W y) : Evals R G B (fun i => Loc.conj (X i)) W fun i => star (y i) := by
  obtain ⟨V, ϑ, Y, p, t, m, k, e⟩ := h
  have void {X W} (h : Void R G X W) : Void R G (fun i => Loc.conj (X i)) W :=
    ⟨fun i => Change.conj.step (h.1 i), h.2.imp fun _ k => ⟨k.1, k.2.1, k.2.2.conj.congr (by simp)⟩⟩
  refine ⟨V, ϑ, _, ⟨p.1, p.2, p.3, void p.4⟩, ⟨?_, t.2.conj, (void t.3).congr (by simp)⟩, m, k, e.star.congr fun i => by simp [ev_apply, eval_conj (t.1.step i)]⟩
  refine t.1.induction (M := fun R X => ∀ G, (all R G).Solid fun i => Loc.conj (X i)) ?_ ?_ ?_ ?_ ?_ ?_ G <;>
    simp only [map_one, Loc.conj_smul, map_mul, map_add, map_sum, Loc.conj_cut, Loc.conj_divisor]
  exacts [fun _ => .one, fun m b G => (m G).smul (b.mono (by simp)), fun m _ v G => (m G).mul (.dv (actual v)), fun m v G => (solid_cut v).mul (m G),
    fun m k G => (m G).add (k G), fun b m G => .sum_finset b (m _)]

protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (h : Evals R G B X W y) : Evals R (fun i => flow (t i) ⁻¹' G i) (fun i p => B i (flow (t i) p))
    (fun i => Loc.pull (flow (t i)) (X i)) (fun i p => W i (flow (t i) p)) fun i => (isMap_flow P (t i)).pull (y i) := by
  obtain ⟨V, ϑ, Y, p, q, m, k, e⟩ := h
  have void {X W} (h : Void R G X W) : Void R (fun i => flow (t i) ⁻¹' G i) (fun i => Loc.pull (flow (t i)) (X i)) fun i p => W i (flow (t i) p) :=
    let ⟨x, _, u, l, a⟩ := h; ⟨fun i => (Change.pull _).step (x i), _, (u.flow b).full, l.flow b, (a.flow b).full.congr (by simp)⟩
  refine ⟨_, _, _, ⟨(p.1.flow b).full, ((actual (G := G) p.2).flow b).normed, under_iff.2 ((under_iff.1 p.3).flow b), void p.4⟩,
    ⟨?_, (q.2.flow b).full, (void q.3).congr (by simp)⟩, m.flow b, fun i p => k i _,
    (e.flow b).congr fun i => by simp only [ev_apply, map_sub, ← eval_pull (q.1.step i)]⟩
  refine q.1.induction (M := fun R X => ∀ G (t : _ → ℝ), Bounded R (fun i => Real.exp |t i|) → (all R G).Solid fun i => Loc.pull (flow (t i)) (X i))
    ?_ ?_ ?_ ?_ ?_ ?_ _ t b <;> simp only [map_one, map_smul, map_mul, map_add, map_sum, Loc.pull_cut, Loc.pullback_divisor]
  exacts [fun _ _ _ => .one, fun m c G t b => (m G t b).smul c, fun m _ v G t b => (m G t b).mul (.dv (actual ((actual (G := G) v).flow b).normed)),
    fun m v G t b => (solid_cut ((actual (G := G) v).flow b).normed).mul (m G t b), fun m k G t b => (m G t b).add (k G t b),
    fun c m G t b => .sum_finset c (m _ _ (b.comp Sigma.fst))]

theorem of_void (g : (all R G).Good W) (h : Void R G X W) : Evals R G B X W fun _ => 0 :=
  evals_of_part_of_tall_of_error (Y := fun _ => 0) ⟨g, .const .zero, under_iff.2 .zero, by simpa⟩ ⟨.zero, .zero ((slim_abs_of_good .zero).add (slim_abs_of_good g)), (h.of_le (by simp)).congr (by simp)⟩
    (.of_eq (by simp))

theorem zero_left (g : (all R G).Good W) : Evals R G B (fun _ => 0) W fun _ => 0 :=
  of_void g ⟨fun _ => .zero, _, slim_abs_of_good g, below_of_le (by simp), Null.zero.congr (by simp)⟩

protected theorem add (h : Evals R G B X W y) (k : Evals R G B X' W y') : Evals R G B (fun i => X i + X' i) W fun i => y i + y' i := by
  obtain ⟨⟨_, p, -⟩, _, q, -⟩ := And.intro h.exists_part k.exists_part
  obtain ⟨V, v, u, l, m⟩ := exists_normed_truncation p.good (p.normed.abs.add q.normed.abs) (fun _ _ => by positivity) (under_add (under_le p.3 (by simp)) (under_le q.3 (by simp)))
  have a := (p.beyond (by simp)).mono m
  have b := (q.beyond (by simp)).mono m
  obtain ⟨⟨Y, t, e⟩, Y', t', e'⟩ := And.intro (h.exists_agreesAtSmallHeights_and_err ⟨p.good, v, u, a⟩ l) (k.exists_agreesAtSmallHeights_and_err ⟨p.good, v, u, b⟩ l)
  exact evals_of_part_of_tall_of_error ⟨p.good, v, u, a.add b⟩ ⟨t.1.add t'.1, t.2.add t'.2, (t.3.add t'.3).congr fun _ => by ring⟩ ((e.add e').congr fun _ => by rw [map_add]; ring)

protected theorem smul (h : Evals R G B X W y) (b : Bounded R c) : Evals R G B (fun i => c i • X i) W fun i => c i • y i :=
  let ⟨_, _, _, p, t, m, k, e⟩ := h
  ⟨_, _, _, ⟨p.1, p.2, p.3, p.4.smul b⟩, ⟨t.1.smul b, t.2.smul b, (t.3.smul b).congr fun _ => smul_sub ..⟩, m, k, (e.smul b).congr fun _ => by rw [map_smul, smul_sub]⟩

protected theorem sub (h : Evals R G B X W y) (k : Evals R G B X' W y') : Evals R G B (fun i => X i - X' i) W fun i => y i - y' i :=
  (h.add (k.smul (.const (-1)))).congr (fun _ => by module) (by simp) fun _ => by module

protected theorem sum {s : Finset J} {X : J → ι → Loc P} {y : J → ι → Cls P} (g : 𝒯.Good W) (h : ∀ j ∈ s, Evals R 𝒯.good B (X j) W (y j)) :
    Evals R 𝒯.good B (fun i => ∑ j ∈ s, X j i) W fun i => ∑ j ∈ s, y j i := by
  induction s using cons_induction with
  | empty => exact zero_left g.full
  | cons a s _ ih => simp only [sum_cons]; exact (h a (by simp)).add (ih fun j m => h j (by simp [m]))

theorem sum_finset {X : ∀ i, A i → Loc P} {y : ∀ i, A i → Cls P} (g : 𝒯.Good W) (b : Bounded R fun i => (#(s i) : ℝ))
    (h : Evals (fun x : Σ i, s i => R x.1) (fun x => 𝒯.good x.1) (fun x => B x.1) (fun x => X x.1 x.2) (fun x => W x.1) fun x => y x.1 x.2) :
    Evals R 𝒯.good B (fun i => ∑ a ∈ s i, X i a) W fun i => ∑ a ∈ s i, y i a := by
  replace g : (all R 𝒯.good).Good W := g.full
  obtain ⟨U, p, -⟩ := h.exists_part
  obtain ⟨U, rfl⟩ := exists_terms U
  obtain ⟨V, v, u, l, m⟩ := exists_normed_truncation (B := B) g (.sum_finset (u := fun i a p => |U i a p|) b p.normed.abs) (fun _ _ => by positivity) (under_sum b (under_le p.3 (by simp)))
  have a := (p.beyond fun x p => single_le_sum (f := fun a => |U x.1 a p|) (by simp) x.2.2).mono (m.comp Sigma.fst)
  obtain ⟨Y, t, e⟩ := h.exists_agreesAtSmallHeights_and_err ⟨p.good, v.comp Sigma.fst, u.comp Sigma.fst, a⟩ (l.comp Sigma.fst)
  obtain ⟨Y, rfl⟩ := exists_terms Y
  have w := (slim_abs_of_good (good v)).add (slim_abs_of_good g)
  refine evals_of_part_of_tall_of_error ⟨g, v, u, .sum_finset (g.sub (good v)) b a⟩ ⟨.sum_finset b t.1, .sum_finset w b t.2, ?_⟩ ?_ <;> simp only [map_sum, ← sum_sub_distrib]
  exacts [.sum_finset w.good b t.3, .sum_finset b e]

theorem void (h : Evals R G B X W y) (e : Void R G (fun i => X i - X' i) W) : Evals R G B X' W y := by simpa using h.sub (of_void h.isGood e)

theorem null (h : Evals R 𝒯.good B X W y) (k : 𝒯.Slim U) (e : 𝒯.Null fun i => cut (U i) * (X i - X' i)) (m : 𝒯.Below W U)
    (st : ∀ i, Step (X' i) := by tame) : Evals R 𝒯.good B X' W y :=
  let ⟨_, x, _⟩ := h.exists_test; h.void ⟨fun i => (x.step i).sub (st i), _, k.full, m, e.full⟩

theorem mul_poly {η : ι → Poly P} (h : Evals R G B X W y) (s : (all R G).Solid fun i => poly (η i)) (b : Bdd R fun i => Poly.lift complexFunctionClass (η i)) :
    Evals R G B (fun i => X i * poly (η i)) W fun i => y i * Poly.lift complexFunctionClass (η i) :=
  let ⟨_, _, _, p, t, m, k, e⟩ := h
  have x := IsTest.poly t.2.slim s.tame
  ⟨_, _, _, ⟨p.1, p.2, p.3, p.4.mul x (m.sub (Below.refl.of_le k))⟩, ⟨t.1.mul s, t.2.mul x, (t.3.mul x .refl).congr fun _ => sub_mul ..⟩, m, k,
    (e.mul b).congr fun i => by simp only [ev_apply, eval_mul_poly (t.1.step i), sub_mul]⟩

theorem divisor_mul₃ (h : Evals R 𝒯.good B X W y) (b : Normed R v) (e : 𝒯.Near u v) : Evals R 𝒯.good B (fun i => dv (u i) * X i) W fun i => cl (v i) * y i := by
  obtain ⟨_, x, m⟩ := h.exists_test
  have := h.mul_poly (η := fun i => .of fun p => v i p) (.dv (actual b)) ((Bdd.cl b).congr (by simp))
  exact (this.congr (X' := fun i => dv (v i) * X i) (fun _ => mul_comm ..) (fun _ _ _ => rfl) (by simp [mul_comm])).void
    ((Void.mul ⟨fun _ => (Step.dv _).sub (.dv _), _, x.slim, m, (Null.near e.symm).full.mul_left (.cut x.slim)⟩ x m).congr fun _ => sub_mul ..)

end Evals

namespace Theory

theorem IsTest.exists_evals (h : 𝒯.IsTest ϑ X) (l : 𝒯.Below W ϑ) (b : Normed R V) (e : 𝒯.Near W V) (u : Under R V B) :
    ∃ y, Evals R 𝒯.good B X W y ∧ ∀ k, (∀ i, Homog k (X i)) → ∀ i, y i ∈ grade P (k + 1) := by
  obtain ⟨Y, y, t, v, g⟩ := exists_presentation_up_to_bounded_multiple (G := 𝒯.good) h.full (slim_abs_of_good (Values.good b)) (l.near e.symm).abs
  exact ⟨_, Part.evals ⟨(Values.good b).near e, b, u, .of_idle h.step e⟩ ⟨y, t, v.mono (l.near e.symm).abs⟩ ((below_of_le (by simp)).near e) (by simp),
    fun k x i => sub_mem (y.mem_grade (g k x i) (b.divisor i)) (y.mem_grade (g k x i) (b.neg.divisor i))⟩

theorem Solid.evals (h : 𝒯.Solid Y) (x : 𝒯.IsTest ϑ X) (k : 𝒯.Null fun i => GaussianTensorProducts.cut (ϑ i) * (X i - Y i)) (b : Normed R V) (z : ∀ i p, 0 ≤ V i p)
    (e : 𝒯.Near W V) (l : ∀ i, ∀ p ∈ 𝒯.good i, W i p ≤ ϑ i p) : Evals R 𝒯.good V X W fun i => eval (V i) (Y i) := by
  have v : 𝒯.full.Slim V := slim (Values.good b) z
  have near : 𝒯.Near V fun i p => min (V i p) (ϑ i p) := IsNegligibleAtGoodPlaces.of_le e fun i p g => by have := l i p g; grind
  have t := test_near ((x.congr_null k h.step).full.mono (v.min x.slim.full) h.step (by simp)) h.tame.full v near
  have m : 𝒯.Below V ϑ := (Below.refl.of_le fun i p g => by have := z i p; have := x.slim.nonneg i p g; grind).near near
  exact (Part.evals (G := 𝒯.good) ⟨v.good.near e, b, .refl, .of_idle x.step e⟩ ⟨h.full (𝒮 := 𝒯), t, fun i => (x.step i).sub (h.step i), _, x.slim.full, m, k.full⟩
    (Below.refl.near e) fun i p _ => (abs_of_nonneg (z i p)).le).congr (fun _ => rfl) (by simp) fun i => ev_nonneg (z i)

theorem Solid.evals_self (h : 𝒯.Solid X) (x : 𝒯.IsTest ϑ X) (b : Normed R V) (z : ∀ i p, 0 ≤ V i p) (l : 𝒯.IsNegligibleAtGoodPlaces fun i p => max (V i p - ϑ i p) 0) :
    Evals R 𝒯.good V X V fun i => eval (V i) (X i) :=
  have e : 𝒯.Near (fun i p => min (V i p) (ϑ i p)) V := l.of_le (by grind)
  (h.evals x (Null.zero.congr (by simp)) b z e (by simp)).near e

theorem IsTest.evals_zero (h : 𝒯.IsTest ϑ X) (_ : 𝒯.Below W ϑ) (g : 𝒯.Good W) (k : 𝒯.Slim U) (e : 𝒯.Null fun i => cut (U i) * X i) (m : 𝒯.Below W U) :
    Evals R 𝒯.good B X W fun _ => 0 := .of_void g.full ⟨h.step, _, k.full, m, e.full⟩

theorem IsTest.evals_lives (h : 𝒯.IsTest ϑ X) (l : 𝒯.Below W ϑ) (g : 𝒯.Good W) (k : 𝒯.Lives S fun i => cut (ϑ i) * X i)
    (e : NegligibleOn R (fun i => 𝒯.good i ∩ S i) W) : Evals R 𝒯.good B X W fun _ => 0 := by
  obtain ⟨δ, d, -, le⟩ := e.exists_pos
  obtain ⟨u, m⟩ := trim (G := 𝒯.good) g.full d
  refine .of_void g.full ⟨h.step, _, u.min h.slim.full, below_min m l, (((Lives.cut u).mul k.full).null fun i p g ⟨a, b⟩ => ?_).congr fun i => by rw [cut_min, mul_assoc]⟩
  exact (le i p ⟨g, b⟩).not_gt (by simpa using a)

theorem _root_.GaussianTensorProducts.Normed.evals_one (b : Normed R V) (e : 𝒯.Near W V) (u : Under R V B) : Evals R 𝒯.good B (fun _ => 1) W fun i => cl (V i) :=
  have v := slim_abs_of_good (G := 𝒯.good) (Values.good b)
  ⟨V, _, _, ⟨(Values.good b).near e, b, u, .of_idle (fun _ => .one) e⟩, ⟨.one, .one v, fun _ => Step.one.sub .one, _, v, .refl, Null.zero.congr (by simp)⟩,
    (below_of_le (by simp)).near e, by simp, .of_eq fun i => by rw [ev_apply, eval_one', eval_one', ← cl_parts, sub_self]⟩

end Theory
end GaussianTensorProducts
