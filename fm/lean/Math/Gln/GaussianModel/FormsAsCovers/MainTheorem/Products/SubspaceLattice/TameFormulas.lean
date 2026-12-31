import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.NearlyBijectiveScalars

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g g' : Point} {W : Stage F} {a δ : ι → Deg H}
  {N A : W.Sub} {I J : W.Part} {η : ℝ}

theorem Frame.exists_diagonal {p : ℕ → ι → Prop} (h : ∀ m, ∀ᶠ n in F.𝒰, p m n) : ∃ f : ι → ℕ, Tendsto f F.𝒰 atTop ∧ ∀ᶠ n in F.𝒰, p (f n) n := by
  classical
  obtain ⟨c, t⟩ := F.count
  exact ⟨fun n => Nat.findGreatest (p · n) (c n), tendsto_atTop.2 fun m => ((t.eventually_ge_atTop m).and (h m)).mono fun _ k => Nat.le_findGreatest k.1 k.2,
    (h 0).mono fun n => Nat.findGreatest_spec (P := (p · n)) (Nat.zero_le _)⟩

namespace Stage

section

variable (x : W.Central δ) (t : F.Tiny δ) (c : ∀ n, IsConvex (δ n).1) (inv : ∀ n, IsUnit (x.z n).1) (p : g.Pos) (h : F.Near g a)
include t c inv p h

theorem Central.onto_top : Onto (fun _ : Unit => x) a ⊤ := by
  have k : F.Near g (a + δ) := (h.add t).congr
  rw [Onto, iSup_const]; exact x.null_coker t c inv (k.above p) (k.near_below p)

theorem Central.into_bot : Into (fun _ : Unit => x) a ⊥ := Stage.into_bot (x.onto_top t c inv p h) <| by
  have := (x.onto_top t c inv p h).sub (x.null_ker t c inv (h.above p) (h.near_below p))
  rw [iSup_const, sub_zero] at this; exact this.congr fun n => by simp; linarith [x.index a n]

theorem Sub.IsTame.onto (k : N.IsTame g) : Onto (fun _ : Unit => x) a N := by
  have := ((k (a := a + δ) (h.add t).congr).sub (k h)).add (null_of_le (x.into_bot t c inv p h).ker fun n =>
    relLength_mono₂ (inf_le_right (a := .pi .univ fun _ => (N n).1 _)) le_rfl)
  rw [sub_self, add_zero] at this
  exact this.congr fun n => by have := index_glue (fun _ : Unit => x) a N n; simp only [Fintype.card_unit, Nat.cast_one, one_mul] at this; linarith

theorem Sub.IsTame.into (k : N.IsTame g) : Into (fun _ : Unit => x) a N := (k.onto x t c inv p h).into (x.into_bot t c inv p h)

end

theorem Sub.isTame_of_onto (p : g.Pos) (h : ∀ ⦃δ a⦄ (x : W.Central δ), F.Tiny δ → (∀ n, IsConvex (δ n).1) → (∀ n, IsUnit (x.z n).1) → F.Near g a →
    Onto (fun _ : Unit => x) a N) : N.IsTame g := fun a near => by
  have key {δ a} (t : F.Tiny δ) (c : ∀ n, IsConvex (δ n).1) (k : F.Near g a) : F.Null fun n => term (a + δ) N ⊥ n - term a N ⊥ n := by
    obtain ⟨x, u⟩ := W.exists_central c
    simpa using (h x t c u k).tendsto (x.into_bot t c u p k)
  obtain ⟨δ, t, c⟩ := near.exists_convex
  have := ((key (t.add near) (c · |>.2) (F.near_deg g)).sub (key t (c · |>.1) near)).add (N.tendsto_size g)
  rw [show F.deg g + (δ + (a - F.deg g)) = a + δ by abel] at this; simpa using this

namespace Sub.IsTame

theorem top (p : g.Pos) : (⊤ : W.Sub).IsTame g := isTame_of_onto p fun _ _ x t c u => x.onto_top t c u p

theorem bot (p : g.Pos) : (⊥ : W.Sub).IsTame g := isTame_of_onto p fun _ _ _ _ _ _ _ => .bot

theorem sup (h : N.IsTame g) (k : A.IsTame g) (p : g.Pos) : (N ⊔ A).IsTame g :=
  isTame_of_onto p fun _ _ x t c u n => (h.onto x t c u p n).sup (k.onto x t c u p n)

theorem inf (h : N.IsTame g) (k : A.IsTame g) (p : g.Pos) : (N ⊓ A).IsTame g :=
  isTame_of_onto p fun _ _ x t c u n => (h.onto x t c u p n).inf (k.into x t c u p n)

theorem push (h : N.IsTame g) (v : W.Endo e) (p : g.Pos) : (v.push N).IsTame (g + e) :=
  isTame_of_onto (p.add e) fun _ a x t c u n => sub_add_cancel a v.shift ▸ (h.onto x t c u p (n.add v.near.neg).congr).push v

theorem pull (h : N.IsTame (g + e)) (v : W.Endo e) (p : g.Pos) : (v.pull N).IsTame g :=
  isTame_of_onto p fun _ _ x t c u n => (x.onto_top t c u p n).pull (h.into x t c u (p.add e) (n.near_add v.near))

theorem tendsto (h : N.IsTame g) (k : A.IsTame g) (p : g.Pos) (n : F.Near g a) : Tendsto (term a N A) F.𝒰 (𝓝 (exc g (.principal N) (.principal A))) := by
  rw [term_sub, excess_principal]; exact (h.sup k p n).sub (k n)

theorem excess_principal_push_eq_pull (h : N.IsTame g) (k : A.IsTame (g + e)) (v : W.Endo e) (p : g.Pos) :
    exc (g + e) (.principal (v.push N)) (.principal A) = exc g (.principal N) (.principal (v.pull A)) :=
  tendsto_nhds_unique ((h.push v p).tendsto k (p.add e) ((F.near_deg g).near_add v.near)) (v.term_push .. ▸ h.tendsto (k.pull v p) p (F.near_deg g))

theorem exists_small (h : N.IsTame g) (p : g.Pos) (q : 0 < η) : ∃ e : Point, e.Pos ∧ ∃ z : W.Scalar e, exc g (.principal N) (.principal (z.endo.push N)) ≤ η := by
  by_contra! bad
  let e (m : ℕ) : Point := fun _ => 1 / (m + 1)
  choose x u using fun m => W.exists_central (F.convex_deg (e m))
  have l m : ∀ᶠ n in F.𝒰, η < term (F.deg g) N ((x m).push N) n := (tendsto_excess₂ g N _).eventually_const_lt (bad (e m) (fun _ => by positivity) ⟨(x m).z, (x m).mem⟩)
  obtain ⟨f, t, l⟩ := F.exists_diagonal l
  have tiny : F.Tiny fun n => F.deg (e (f n)) n := fun θ z => (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t).eventually_le_const z).mono fun n k =>
    ⟨Divisors.add_mem (Divisors.smul_mem z.le (F.convex_deg ..)) (F.convex_deg ..),
      conv (F.convex_sub (g := e (f n)) (e := 1) (s := 1) (t := θ) (fun _ => by simpa [e] using k) n)⟩
  let y : W.Central fun n => F.deg (e (f n)) n := ⟨fun n => (x (f n)).z n, fun n => (x (f n)).mem n⟩
  have := h.onto (a := F.deg g - fun n => F.deg (e (f n)) n) y tiny (fun n => F.convex_deg _ n) (fun n => u (f n) n) p tiny.neg.congr
  rw [Onto, iSup_const, sub_add_cancel] at this
  exact q.not_ge (ge_of_tendsto this (l.mono fun n k => by simpa only [term, Central.push, Central.u, y] using k.le))

end Sub.IsTame

theorem _root_.FormsAsCovers.Summit.Products.Lat.Frame.Axis.greatest (x : F.Axis) (t : ℚ≥0) (n p) :
    IsGreatest (.range fun j => X.val _ p ((t : ℚ) • x.Q.vertex n j)) ((F.deg (x.i.by t) n).1 p) := by
  simpa [F.deg_by, x.eq, map_rat_smul, Rat.smul_def, ← Set.range_comp'] using (monotone_mul_left_of_nonneg (t.cast_nonneg (α := ℝ))).map_isGreatest (x.Q.greatest n p)

variable (W) in
def slowUnit (t : ℚ≥0) (k : ℕ) (l : Fin (k + 1)) : W.Scalar (Dir.slow.by (k * t)) :=
  ⟨fun n => Lat.unit _ (((k - l.1) * t : ℚ) • F.slow.vertex n 0 + (l.1 * t : ℚ) • F.slow.vertex n 1), fun n => unit_mem _ fun p => by
    have a := mul_le_mul_of_nonneg_left ((F.slow.greatest n p).2 ⟨0, rfl⟩) (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 l.is_le)) (t.cast_nonneg (α := ℝ)))
    have b := mul_le_mul_of_nonneg_left ((F.slow.greatest n p).2 ⟨1, rfl⟩) (mul_nonneg l.1.cast_nonneg (t.cast_nonneg (α := ℝ)))
    simp [F.deg_by, Frame.dir, map_rat_smul, Rat.smul_def] at a b ⊢; linarith⟩

def Scalar.central (z : W.Scalar e) : W.Central (F.deg e) := ⟨z.1, z.2⟩

theorem slow_spans (t : ℚ≥0) {n} {a : Deg H} (c : IsConvex (a - (t : ℝ) • F.slow.deg n).1) (k : ℕ) :
    ((⨆ l, (W.slowUnit t k l).endo.push ⊤) n).1 (a + F.deg (Dir.slow.by (k * t)) n) = ⊤ := by
  simp only [Sub.iSup_apply, Scalar.push_apply _ _ rfl, Pi.top_apply, GradedSubmodules.top_apply, Submodule.map_top]
  induction k with
  | zero => exact top_unique (le_iSup_of_le 0 (by simp only [slowUnit]; rw [show F.deg _ n = 0 by simp, add_zero]; simp [of_one]))
  | succ k h =>
    have z := divides_units (W.Y n) (F.slowAxis.greatest t n)
    have e : F.deg (Dir.slow.by t) n + F.deg (Dir.slow.by (k * t)) n = F.deg (Dir.slow.by ((k + 1 : ℕ) * t)) n := by simp only [F.deg_by]; push_cast; module
    refine top_unique ((z.spans (δ := ((d + 1 : ℝ) ^ Fintype.card (Fin 2)) • F.deg (Dir.slow.by t) n) (W.isTame.regular n) (a := a + F.deg (Dir.slow.by (k * t)) n)
      (conv (Divisors.add_mem c (F.convex_deg (Dir.slow.by (k * t)) n)) (by simp [F.deg_by, Frame.dir]; module)) (F.convex_deg ..) (by rw [← e]; abel)).ge.trans (iSup_le fun j : Fin 2 => ?_))
    rw [← Submodule.map_top, ← h, Submodule.map_iSup]
    refine iSup_le fun l => le_iSup_of_le ⟨l.1 + j.1, by omega⟩ (le_of_eq ?_)
    rw [← LinearMap.range_comp, ← ModuleCat.hom_comp, ← (W.M n).act_mul _ _ (of_mem ..) (add_comm ..)]
    congr 3
    refine (of_mul (z.mem j) ((W.slowUnit t k l).2 n) e).symm.trans (congrArg (fun x : Subring.center _ => (W.Y n).all.of (F.deg (Dir.slow.by ((k + 1 : ℕ) * t)) n) x.1)
      ((unit_add ..).symm.trans (congrArg _ ?_)))
    fin_cases j <;> simp <;> module

theorem size_top_le (t : ℚ≥0) (k : ℕ) (h : g .slow = t) : (k + 1) * Sub.size (⊤ : W.Sub) g = Sub.size (⊤ : W.Sub) (g + Dir.slow.by (k * t)) := by
  obtain ⟨g, z, rfl⟩ : ∃ g₀ : Point, g₀ .slow = 0 ∧ g₀ + Dir.slow.by t = g := ⟨Function.update g .slow 0, by simp, funext fun i => by cases i <;> simp [h]⟩
  have step (g) : Sub.size (⊤ : W.Sub) g + Sub.size (⊤ : W.Sub) (g + Dir.slow.by t + Dir.slow.by t) = 2 * Sub.size (⊤ : W.Sub) (g + Dir.slow.by t) := by
    refine tendsto_nhds_unique ((Sub.tendsto_size ..).add (Sub.tendsto_size ..)) (((Sub.tendsto_size ..).const_mul 2).congr fun n => ?_)
    have z := divides_units (W.Y n) (F.slowAxis.greatest t n)
    simp only [term_top, F.deg_add, ← add_div, ← mul_div_assoc]
    rw [z.pencil (δ := ((d + 1 : ℝ) ^ Fintype.card (Fin 2)) • F.deg (Dir.slow.by t) n) (W.isTame.regular n) (F.convex_deg g n) (F.convex_deg ..)]
  have e (k : ℕ) : g + Dir.slow.by t + Dir.slow.by ((k + 1 : ℕ) * t) = g + Dir.slow.by t + Dir.slow.by (k * t) + Dir.slow.by t := by
    simp [add_mul, Pi.single_add, add_assoc]
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => have := step g; rw [tendsto_nhds_unique (Sub.tendsto_size g _) (W.null_face z)] at this; simp; linarith
  | more k a b => simp only [e] at b ⊢; push_cast at b ⊢; linarith [step (g + Dir.slow.by t + Dir.slow.by (k * t))]

theorem Sub.IsTame.iSup {κ : Type} [Fintype κ] {N : κ → W.Sub} (h : ∀ k, (N k).IsTame g) (p : g.Pos) : (⨆ k, N k).IsTame g := by
  rw [← Finset.sup_univ_eq_iSup]; exact Finset.sup_induction (p := (Sub.IsTame · g)) (.bot p) (fun _ a _ b => a.sup b p) fun k _ => h k

theorem slow_onto_top {t : ℚ≥0} (k : ℕ) (p : g.Pos) (h : g .slow = t) (n : F.Near g a) : Onto (fun l => (W.slowUnit t k l).central) a ⊤ := by
  have key {a} (n : F.Near g a) := (Sub.IsTame.top (p.add _)).tendsto (.iSup (fun l => (Sub.IsTame.top p).push (W.slowUnit t k l).endo p) (p.add _)) (p.add _)
    (n.near_add (F.near_deg _))
  refine (tendsto_nhds_unique (key (F.near_deg g)) (tendsto_const_nhds (x := 0).congr fun n => ?_) ▸ key n :)
  rw [term_eq, Pi.add_apply, slow_spans t, relLength_eq_zero_of_le le_top, zero_div]
  simpa [F.deg_by, Frame.dir] using F.convex_sub (g := Dir.slow.by t) (e := g) (s := 1) (t := 1) (fun i => by cases i <;> simp [h, NNRat.cast_nonneg]) n

theorem slow_into_bot {t : ℚ≥0} (k : ℕ) (p : g.Pos) (h : g .slow = t) (n : F.Near g a) : Into (fun l => (W.slowUnit t k l).central) a ⊥ :=
  into_bot (slow_onto_top k p h n) <| by
    simpa [size_top_le t k h] using (Sub.IsTame.top (W := W) (p.add _) (n.near_add (F.near_deg (Dir.slow.by (k * t))))).sub ((Sub.IsTame.top (W := W) p n).const_mul (k + 1 : ℝ))

end Stage

end FormsAsCovers.Summit.Products.Lat
