import Gln.GaussianModel.SteinbergForms.Canonical.Purity.TightSplitting.LatticeInclusions
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Forms.IntegralSolutions
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.IdealTransfer

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
open Map (tail)
open RankTwoForms.Heights (Nearly)

set_option linter.unusedSectionVars false

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {s t d e C : ℝ}

theorem exists_comp {f : K.Map ι μ} {g : K.Map κ μ} (h : f.range ≤ g.range) : ∃ c : K.Map ι κ, g.comp c = f := by
  obtain ⟨q, i, r, -⟩ := exists_projector g.ker
  have m (x) : g (q x) = 0 := by simpa using r.le (mem_image.2 ⟨x, mem_top, rfl⟩)
  have e (x) (z : x ∈ g.ker) : q x = x := by obtain ⟨y, -, rfl⟩ := mem_image.1 (r.ge z); exact congr($i y)
  choose c _ k using fun x => mem_image.1 (h (mem_image.2 ⟨x, mem_top, rfl⟩))
  refine ⟨⟨fun x => c x - q (c x), (1 - q).graph.relComp (g.graph.relSymm.relComp f.graph), fun x y => ?_⟩, Lin.Map.ext fun x => ?_⟩
  · suffices (∃ u, g u = f x ∧ u - q u = y) ↔ c x - q (c x) = y by simpa [eq_comm (a := f x)] using this
    refine ⟨?_, fun h => ⟨_, k x, h⟩⟩
    rintro ⟨u, a, rfl⟩
    rw [sub_eq_sub_iff_sub_eq_sub, ← map_sub, e _ (by simp [k, a])]
  change g (c x - q (c x)) = _
  simp [m, k]

theorem exists_near (f : K.Map ι μ) (g : K.Map κ μ) (Z) : ∃ c : K.Map ι κ, exc (f - g.comp c).range Z ≤ exc f.range (g.range ⊔ Z) := by
  obtain ⟨p, i, r, -⟩ := exists_projector (f.preimage (g.range ⊔ Z))
  obtain ⟨q, -, rfl, -⟩ := exists_projector Z
  obtain ⟨c, e⟩ := exists_comp (f := f.comp p) (g := g.copair q) <| (image_comp ..).trans_le <| (image_le_iff.2 r.le).trans <| sup_le
    (image_le_iff.2 fun x _ => mem_preimage.2 (mem_image.2 ⟨Sum.elim x 0, mem_top, by simp⟩))
    (image_le_iff.2 fun x _ => mem_preimage.2 (mem_image.2 ⟨Sum.elim 0 x, mem_top, by simp⟩))
  refine ⟨(Lin.Map.ofMat .fst).comp c, (Generate.excess_image_le₂ _ ⊤ (B := p.range) (image_le_iff.2 (image_le_iff.2 fun x _ => ?_))).trans (by rw [r, FilledFibreForms.excess_preimage₄])⟩
  have a := congr($e (p x)); have b := congr($i x)
  simp only [Lin.Map.comp_apply] at a b
  simp only [mem_preimage]
  exact mem_image.2 ⟨c (p x) ∘ .inr, mem_top, by rw [b] at a; simp [← a, Function.comp_def]⟩

theorem rk_range_neg (f : K.Map ι κ) : rk (-f).range = rk f.range :=
  congrArg rk (SetLike.ext fun x => by simpa using ⟨fun ⟨y, e⟩ => ⟨-y, by simpa using e⟩, fun ⟨y, e⟩ => ⟨-y, by simpa using e⟩⟩)

theorem nearly_tail (t) (f : K.Map Unit Unit) : Nearly 0 (tail t f) (f.act (ball 0)) (ball (-t)) := by
  rw [tail, Map.gens_act]; exact (Map.nearly_act (Map.nearly_ball le_rfl _) f).trans_le (act_le_iff.2 le_rfl)

theorem tail_le {f : K.Map Unit Unit} (h : Nearly d e (f.act (ball 0)) (ball s)) (l : d - s = t := by ring) : tail t f ≤ e := by
  rw [tail, ← gens_twist d, ← l]; simpa [-gens_twist] using h.gens_le

theorem tail_scalar (s t) (f : K.Map Unit Unit) : tail t (scalarMap s * f) = tail (s + t) f := by
  rw [tail, tail, act_mul, act_scalarMap, ← gens_twist s (f.act _)]; simp [-gens_twist]

noncomputable def head (t : ℝ) (f : K.Map Unit Unit) : ℝ := gens (ball t) (f.act (ball 0))

def Mild (φ : K.Map Unit Unit → ℝ) : Prop := ∃ C ≥ 0, ∀ f g, φ f ≤ φ g + C * rk (f - g).range

theorem Mild.bdd {φ : K.Map Unit Unit → ℝ} {P : Type} (f : P → _) : Mild φ → Bdd fun y => φ (f y) := fun ⟨C, p, h⟩ => ⟨|φ 0| + C, fun y => abs_le.2
  ⟨by nlinarith [h 0 (f y), rk_le_one (0 - f y).range, neg_abs_le (φ 0)], by nlinarith [h (f y) 0, rk_le_one (f y - 0).range, le_abs_self (φ 0)]⟩⟩

theorem mild_rank : Mild fun f : K.Map Unit Unit => rk f.range := ⟨1, zero_le_one, fun f g => by simpa using Map.rk_add_le g (f - g) ⊤⟩

theorem mild_tail (t) : Mild (K := K) (tail t) := ⟨1, zero_le_one, fun f g => by grw [← Map.tail_le _ t]; simpa using Map.tail_add (f - g) g t⟩

theorem mild_head (t) : Mild (K := K) (head t) := ⟨1, zero_le_one, fun f g => by
  have : Nearly 0 (gens (ball t) (g.act (ball 0))) (ball t) (g.act (ball 0)) := (Nearly.of_gens (ball t) (g.act (ball 0))).trans_le (by simp)
  rw [← rk_range_neg, neg_sub]; simpa only [add_zero, twist_zero, one_mul] using! (this.trans (Map.nearly_sub g f _)).gens_le⟩

theorem mild_dep [SteinbergRankThree.Datum] (p : 0 ≤ t) : Mild fun f : K.Map Unit Unit => dep t (f.act (ball 0)) ⊥ := ⟨t, p, fun f g => by
  dsimp only; grw [dep_triangle p _ (g.act (ball 0)), ← dep_inf_ball, Generate.dep_le_gens p inf_le_right, ← ((Map.nearly_sub f g (ball 0)).of_le_left (inf_le_left (b := ball 0))).gens_le]
  simp [add_comm]⟩

@[fun_prop] theorem bdd_head {P : Type} (t) (f : P → K.Map Unit Unit) : Bdd fun y => head t (f y) := (mild_head t).bdd f

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {J : Type} {𝒱 : Ultrafilter J}

variable (𝒱 Y) in
abbrev Germ := Map.Germs (𝒱 : Filter J) fun _ => Y

variable (𝒱) in
noncomputable abbrev mk : (J → Y.Pt → K.Map Unit Unit) →+* Germ Y 𝒱 := Map.germ (Y := fun _ => Y) _

variable (𝒱) in
noncomputable abbrev val : (J → Y.Pt → Bop K) →+* Germ Y 𝒱 := Map.form (Y := fun _ => Y) _

theorem val_eq (a : J → Y.Pt → Bop K) : val 𝒱 a = mk 𝒱 fun j y => Bop.val (a j y) := rfl

theorem mk_surjective : Function.Surjective (mk (Y := Y) 𝒱) := Map.germ_surjective

variable {x y z : Germ Y 𝒱} {φ : K.Map Unit Unit → ℝ} {f : J → Y.Pt → K.Map Unit Unit}

noncomputable def avg (φ : K.Map Unit Unit → ℝ) (x : Germ Y 𝒱) : ℝ := limUnder 𝒱 fun j => Y.gauss.mean fun y => φ ((mk_surjective x).choose j y)

theorem Mild.tendsto (h : Mild φ) (f : J → Y.Pt → _) : Tendsto (fun j => Y.gauss.mean fun y => φ (f j y)) 𝒱 (𝓝 (avg φ (mk 𝒱 f))) := by
  have e := (mk_surjective (mk 𝒱 f)).choose_spec
  unfold avg; generalize (mk_surjective (mk 𝒱 f)).choose = g at e
  obtain ⟨B, b⟩ := h.bdd id
  obtain ⟨r, -, t⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds' (𝒱.map fun j => Y.gauss.mean fun y => φ (g j y)) (univ_mem' (f := 𝒱.1) fun j =>
    ⟨by simpa using Y.gauss.mean.mono (fun y => (abs_le.1 (b (g j y))).1) (by fun_prop) (h.bdd _), Weight.le_const _ (fun y => (abs_le.1 (b (g j y))).2) (h.bdd _)⟩)
  replace t : Tendsto (fun j => Y.gauss.mean fun y => φ (g j y)) 𝒱 (𝓝 r) := t
  have ⟨C, _, k⟩ := h
  have le (f g : J → Y.Pt → K.Map Unit Unit) (j) : (Y.gauss.mean fun y => φ (f j y)) ≤ (Y.gauss.mean fun y => φ (g j y)) + C * Map.size (Y := fun _ => Y) (f - g) j := by
    simpa [Map.size] using Y.gauss.mean.mono (fun y => k (f j y) (g j y)) (h.bdd _) ((h.bdd (g j)).add (by fun_prop))
  rw [t.limUnder_eq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using t.sub ((Map.germ_eq.1 e).const_mul C)) (by simpa using t.add ((Map.germ_eq.1 e.symm).const_mul C))
    (fun j => sub_le_iff_le_add.2 (le g f j)) (le f g)

noncomputable def rank (x : Germ Y 𝒱) : ℝ := avg (rk ·.range) x

noncomputable def tl (t : ℝ) (x : Germ Y 𝒱) : ℝ := avg (tail t) x

variable (𝒱) in
theorem tendsto_rank (f : J → Y.Pt → K.Map Unit Unit) : Tendsto (fun j => Y.gauss.mean fun y => rk (f j y).range) 𝒱 (𝓝 (rank (mk 𝒱 f))) := mild_rank.tendsto f

variable (𝒱) in
theorem tendsto_germTail (t) (f : J → Y.Pt → K.Map Unit Unit) : Tendsto (fun j => Y.gauss.mean fun y => tail t (f j y)) 𝒱 (𝓝 (tl t (mk 𝒱 f))) := (mild_tail t).tendsto f

section

variable (x y)

theorem rank_nonneg : 0 ≤ rank x := by
  obtain ⟨f, rfl⟩ := mk_surjective x; exact ge_of_tendsto' (tendsto_rank 𝒱 f) fun _ => Weight.nonneg _ fun _ => rk_nonneg _

theorem rank_le_one : rank x ≤ 1 := by
  obtain ⟨f, rfl⟩ := mk_surjective x; exact le_of_tendsto' (tendsto_rank 𝒱 f) fun _ => Weight.le_const _ fun _ => rk_le_one _

theorem rank_add : rank (x + y) ≤ rank x + rank y := by
  obtain ⟨f, rfl⟩ := mk_surjective x; obtain ⟨g, rfl⟩ := mk_surjective y
  exact le_of_tendsto_of_tendsto' (tendsto_rank 𝒱 (f + g)) ((tendsto_rank 𝒱 f).add (tendsto_rank 𝒱 g)) (Map.size_add (Y := fun _ => Y) f g)

theorem rank_mul : rank (x * y) ≤ rank x ∧ rank (x * y) ≤ rank y ∧ rank x + rank y ≤ rank (x * y) + 1 := by
  obtain ⟨f, rfl⟩ := mk_surjective x; obtain ⟨g, rfl⟩ := mk_surjective y
  have a := tendsto_rank 𝒱 f; have b := tendsto_rank 𝒱 g; have c := tendsto_rank 𝒱 (f * g)
  exact ⟨le_of_tendsto_of_tendsto' c a fun _ => Weight.mono _ fun _ => (Map.rk_mul_le ..).1, le_of_tendsto_of_tendsto' c b fun _ => Weight.mono _ fun _ => (Map.rk_mul_le ..).2,
    le_of_tendsto_of_tendsto' (a.add b) (c.add_const 1) fun j => by simpa using Y.gauss.mean.mono fun y => Map.le_rk_mul (f j y) (g j y)⟩

theorem germTail_le_rank (t) : tl t x ≤ rank x := by
  obtain ⟨f, rfl⟩ := mk_surjective x; exact le_of_tendsto_of_tendsto' (tendsto_germTail 𝒱 t f) (tendsto_rank 𝒱 f) fun _ => Weight.mono _ fun _ => Map.tail_le ..

theorem germTail_anti (l : s ≤ t) : tl t x ≤ tl s x := by
  obtain ⟨f, rfl⟩ := mk_surjective x; exact le_of_tendsto_of_tendsto' (tendsto_germTail 𝒱 t f) (tendsto_germTail 𝒱 s f) fun _ => Weight.mono _ fun _ => Map.tail_anti _ l

theorem germTail_add_le (t) : tl t (x + y) ≤ tl t x + tl t y := by
  obtain ⟨f, rfl⟩ := mk_surjective x; obtain ⟨g, rfl⟩ := mk_surjective y
  exact le_of_tendsto_of_tendsto' (tendsto_germTail 𝒱 t (f + g)) ((tendsto_germTail 𝒱 t f).add (tendsto_germTail 𝒱 t g)) fun j => by
    simpa [add_comm] using Y.gauss.mean.mono fun y => Map.tail_add (f j y) (g j y) t

theorem germTail_mul (s t) (l : s + t ≤ d := by linarith) : tl d (x * y) ≤ tl s x + tl t y := (germTail_anti _ l).trans <| by
  obtain ⟨f, rfl⟩ := mk_surjective x; obtain ⟨g, rfl⟩ := mk_surjective y
  exact le_of_tendsto_of_tendsto' (tendsto_germTail 𝒱 _ (f * g)) ((tendsto_germTail 𝒱 s f).add (tendsto_germTail 𝒱 t g)) fun j => by
    simpa [add_comm] using Y.gauss.mean.mono fun y => Map.tail_mul (f j y) (g j y) s t

@[simp] theorem rank_neg : rank (-x) = rank x := le_antisymm (by simpa using (rank_mul (-1) x).2.1) (by simpa using (rank_mul (-1) (-x)).2.1)

end

@[simp] theorem rank_zero : rank (0 : Germ Y 𝒱) = 0 := tendsto_nhds_unique (tendsto_rank 𝒱 0) (by simp [Lin.Map.range])

@[simp] theorem rank_one : rank (1 : Germ Y 𝒱) = 1 := tendsto_nhds_unique (tendsto_rank 𝒱 1) (by simp [Lin.Map.range])

theorem eq_zero_of_rank (h : rank x ≤ 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := mk_surjective x; exact Map.germ_eq_zero.2 (h.antisymm (rank_nonneg _) ▸ tendsto_rank 𝒱 f)

theorem mk_eq {g} (h : ∀ ε > 0, ∀ᶠ j in 𝒱, (Y.gauss.mean fun y => rk (f j y - g j y).range) ≤ ε) : mk 𝒱 f = mk 𝒱 g :=
  sub_eq_zero.1 (eq_zero_of_rank (le_of_forall_gt_imp_ge_of_dense fun ε p => le_of_tendsto (tendsto_rank 𝒱 (f - g)) (h ε p)))

theorem isUnit_iff : IsUnit x ↔ 1 ≤ rank x := by
  have a {x z : Germ Y 𝒱} (e : x * z = 1) : 1 ≤ rank z := by simpa [e] using (rank_mul x z).2.1
  have b {x : Germ Y 𝒱} (h : 1 ≤ rank x) : ∃ z, x * z = 1 := by
    obtain ⟨f, rfl⟩ := mk_surjective x
    choose g k using fun j y => exists_near (1 : K.Map Unit Unit) (f j y) ⊥
    refine ⟨mk 𝒱 g, .symm (mk_eq (f := 1) (g := f * g) fun ε p => ((tendsto_rank 𝒱 f).eventually_const_lt (show 1 - ε < _ by linarith)).mono fun j l => ?_)⟩
    refine (Y.gauss.mean.mono (g := fun y => 1 - rk (f j y).range) fun y => ?_).trans (by simp only [Weight.map_sub, mean_const]; linarith)
    simpa [Lin.Map.range, excess_of_ge₂] using! k j y
  refine ⟨fun ⟨u, e⟩ => a (e ▸ u.inv_mul), fun h => ?_⟩
  obtain ⟨z, e⟩ := b h
  obtain ⟨y, k⟩ := b (a e)
  exact ⟨⟨x, z, e, left_inv_eq_right_inv e k ▸ k⟩, rfl⟩

theorem full_iff : Map.Germs.Full x ↔ IsUnit x := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  exact .trans ⟨fun h => (tendsto_nhds_unique h.tendsto (tendsto_rank 𝒱 f)).le, fun h => ⟨f, rfl, (rank_le_one _).antisymm h ▸ tendsto_rank 𝒱 f⟩⟩ isUnit_iff.symm

theorem rank_unit (h : IsUnit x) (y) : rank (x * y) = rank y ∧ rank (y * x) = rank y := by
  have := isUnit_iff.1 h; have := rank_mul x y; have := rank_mul y x; grind

theorem germTail_nonpos_of_act_ball_le (h : ∀ᶠ j in 𝒱, ∀ᶠ y in Y.gauss.mean.ae, (f j y).act (ball 0) ≤ ball (-t)) : tl t (mk 𝒱 f) ≤ 0 :=
  le_of_tendsto (tendsto_germTail 𝒱 t f) (h.mono fun _ h => (Y.gauss.mean.mono_ae (g := fun _ => 0) (h.mono fun _ l => (gens_of_le l).le)).trans (by simp))

theorem germTail_sum_nonpos {α : Type} {S : Finset α} {x : α → Germ Y 𝒱} (h : ∀ i ∈ S, tl t (x i) ≤ 0) : tl t (∑ i ∈ S, x i) ≤ 0 :=
  Finset.sum_induction _ (tl t · ≤ 0) (fun _ _ a b => (germTail_add_le ..).trans (add_nonpos a b)) ((germTail_le_rank ..).trans (by simp)) h

theorem exists_integral (x : Germ Y 𝒱) : ∃ g : J → Y.Pt → K.Map Unit Unit, (∀ j y, (g j y).act (ball 0) ≤ ball 0) ∧ rank (x - mk 𝒱 g) ≤ tl 0 x := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  choose g i k using fun j y => Generators.exists_solve (f j y) (1 : K.Map Unit Unit) ⊥
  exact ⟨g, i, le_of_tendsto_of_tendsto' (tendsto_rank 𝒱 (f - g)) (tendsto_germTail 𝒱 0 f) fun j => Weight.mono _ fun y => by simpa [tail] using k j y⟩

theorem exists_rep (h : tl 0 x ≤ 0) : ∃ g : J → Y.Pt → K.Map Unit Unit, (∀ j y, (g j y).act (ball 0) ≤ ball 0) ∧ x = mk 𝒱 g :=
  (exists_integral x).imp fun _ k => ⟨k.1, sub_eq_zero.1 (eq_zero_of_rank (k.2.trans h))⟩

theorem tendsto_head {u : (Germ Y 𝒱)ˣ} (e : u = mk 𝒱 f) (p : 0 ≤ t) : Tendsto (fun j => Y.gauss.mean fun y => head t (f j y)) 𝒱 (𝓝 (tl t u⁻¹.1)) := by
  obtain ⟨g, k⟩ := mk_surjective u⁻¹.1
  have a := tendsto_rank 𝒱 (1 - f * g); have b := tendsto_rank 𝒱 (g * f - 1)
  have c := (mild_head t).tendsto (𝒱 := 𝒱) f
  simp only [map_sub, map_mul, _root_.map_one, ← e, k, Units.mul_inv, Units.inv_mul, sub_self, rank_zero] at a b
  have x := c.add b; have z := a.add (tendsto_germTail 𝒱 t g)
  rw [add_zero] at x; rw [zero_add] at z
  suffices tl t (mk 𝒱 g) = avg (head t) (mk 𝒱 f) by rwa [← k, this]
  refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_germTail 𝒱 t g) x fun j => ?_) (le_of_tendsto_of_tendsto' c z fun j => ?_) <;> rw [← Weight.map_add] <;> refine Weight.mono _ fun y => ?_
  · have := Map.nearly_sub (g j y * f j y) 1 (ball 0)
    rw [act_mul, act_one] at this
    exact tail_le ((Map.nearly_act (Map.nearly_ball p _) (g j y)).trans this)
  have := Map.nearly_sub 1 (f j y * g j y) (ball 0)
  rw [act_mul, act_one] at this
  simpa only [zero_add, twist_ball, add_zero] using! (this.trans (Map.nearly_act (Map.nearly_tail p (g j y)) (f j y))).gens_le

noncomputable def power (t : ℝ) : Germ Y 𝒱 := mk 𝒱 fun _ _ => scalarMap t

theorem power_comm (t) (x : Germ Y 𝒱) : Commute (power t) x := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  exact Map.Germs.IsGermOnSites.commute (S := ∅) (T := .univ) ⟨_, rfl, fun _ _ => on_scalarMap ..⟩ ⟨_, rfl, by simp⟩ (by simp)

theorem germTail_power_mul (s t) (x : Germ Y 𝒱) : tl t (power s * x) = tl (s + t) x := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  exact tendsto_nhds_unique (tendsto_germTail 𝒱 t ((fun _ _ => scalarMap s) * f)) (by simpa only [Pi.mul_apply, tail_scalar] using tendsto_germTail 𝒱 (s + t) f)

variable (Y 𝒱) in
def integers : Submonoid (Germ Y 𝒱) where
  carrier := {x | ∀ d > 0, tl d x ≤ 0}
  one_mem' _ p := (germTail_anti _ p.le).trans (germTail_nonpos_of_act_ball_le (f := 1) (by simp))
  mul_mem' a b d p := (germTail_mul _ _ (d / 2) (d / 2)).trans (add_nonpos (a _ (half_pos p)) (b _ (half_pos p)))

theorem mem_integers (h : tl 0 x ≤ 0) : x ∈ integers Y 𝒱 := fun _ p => (germTail_anti _ p.le).trans h

noncomputable def length (C : ℝ) (x : Germ Y 𝒱) : ℝ := avg (fun f => dep C (f.act (ball 0)) ⊥) x

theorem length_mem (p : 0 ≤ C) (x : Germ Y 𝒱) : length C x ∈ Set.Icc 0 C := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  exact isClosed_Icc.mem_of_tendsto ((mild_dep p).tendsto f) (.of_forall fun _ =>
    ⟨Weight.nonneg _ fun _ => dep_nonneg .., Weight.le_const _ fun _ => (dep_le_card p ..).trans (by simp)⟩)

theorem tail_le_len {f g : K.Map Unit Unit} (a : f.act (ball 0) ≤ ball 0) (b : g.act (ball 0) ≤ ball 0) (p : 0 ≤ d) (C h) :
    d * tail (d - C) (g * h) + dep C ((f * g).act (ball 0)) ⊥ ≤ d * (tail 0 h + tail (-C) (f * g * h)) + dep C (g.act (ball 0)) ⊥ := by
  have le : g.submodulePreimage (ball C) ≤ (f * g).submodulePreimage (ball C) := act_le_iff.1 <| by
    grw [act_mul, act_le_iff.2 le_rfl]; simpa [← act_twist] using (twist C).mono a
  have low : ball C ≤ g.submodulePreimage (ball C) := act_le_iff.1 (by simpa [← act_twist] using (twist C).mono b)
  have x := (nearly_tail 0 h).inf (Generate.nearly_preact (f := f * g) ((nearly_tail (-C) (f * g * h)).of_le_left (act_mul (f * g) h _).ge))
  simp only [neg_zero, neg_neg, add_zero, inf_idem] at x
  have y : Nearly d (gens (twist d (ball 0 ⊓ (f * g).submodulePreimage (ball C))) (g.submodulePreimage (ball C))) (ball 0 ⊓ (f * g).submodulePreimage (ball C)) (g.submodulePreimage (ball C)) :=
    Generate.nearly_of_gens le_rfl p inf_le_left
  have z := dep_inf (θ := C) (ball 0) ((f * g).submodulePreimage (ball C)) (g.submodulePreimage (ball C))
  rw [sup_of_le_right low, sup_of_le_right (low.trans le), inf_of_le_right le, dep_eq (M := ball 0 ⊓ _) inf_le_left, sup_of_le_right low] at z
  grw [tail_le ((Map.nearly_act (x.trans y) g).trans_le (act_le_iff.2 le_rfl) |>.of_le_left (act_mul g h _).le), dep_act b le_rfl,
    dep_act (f := f * g) (by grw [act_mul, b, a]) le_rfl, sup_bot_eq, z, ← mul_gens_le_len _ _ p (by within [low])]
  linarith

theorem germTail_inv_add_length_le {x y : (Germ Y 𝒱)ˣ} (a : tl 0 x.1 ≤ 0) (b : tl 0 y.1 ≤ 0) (p : 0 ≤ d) (q : 0 ≤ C) :
    d * tl d x⁻¹.1 + length C (x * y).1 ≤ d * tl C (x * y)⁻¹.1 + length C y.1 := by
  obtain ⟨f, a, ef⟩ := exists_rep a
  obtain ⟨g, b, eg⟩ := exists_rep b
  obtain ⟨h, eh⟩ := mk_surjective (power C * (x * y)⁻¹.1)
  have : d * tl (d - C) (mk 𝒱 (g * h)) + length C (mk 𝒱 (f * g)) ≤ d * (tl 0 (mk 𝒱 h) + tl (-C) (mk 𝒱 (f * g * h))) + length C (mk 𝒱 g) :=
    le_of_tendsto_of_tendsto' (((tendsto_germTail ..).const_mul d).add ((mild_dep q).tendsto _))
      ((((tendsto_germTail ..).add (tendsto_germTail ..)).const_mul d).add ((mild_dep q).tendsto _)) fun j => by
        simpa using Y.gauss.mean.mono fun y => tail_le_len (a j y) (b j y) p C (h j y)
  simp only [map_mul, ← ef, ← eg, eh, ← (power_comm C _).left_comm, germTail_power_mul, ← Units.val_mul, mul_inv_cancel, add_zero, add_sub_cancel, add_neg_cancel] at this
  have one : tl 0 (1 : Germ Y 𝒱) ≤ 0 := germTail_nonpos_of_act_ball_le (f := 1) (by simp)
  rw [show y * (x * y)⁻¹ = x⁻¹ by group, Units.val_one] at this
  linear_combination this + d * one

end SteinbergForms.Canonical.Folding.Cores
