import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GeneralConstants
import Gln.GaussianModel.SteinbergForms.Canonical.NearlyRational

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub
open SteinbergRankThree (Bop)

section
variable {K : Lin} [Tensor K] [ValuedField K] {a b : Type} [Finite a] [Finite b] {s t θ : ℝ}

theorem exists_bop_val_eq_of_act_ball_le {f : K.Map Unit Unit} (h : f.act (ball 0) ≤ ball t) : ∃ x : Bop K, Bop.val x = f := ⟨⟨f, t, h⟩, rfl⟩

theorem len_le_range {f : K.Map a b} (h : f.act (ball 0) ≤ ball s) (l : s ≤ t) : len (f.act (ball 0)) (ball t) ≤ (t - s) * rk f.range := by
  simpa [inf_eq_left.2 h, abs_of_nonneg (sub_nonneg.2 l)] using Filling.FilledFibreForms.len_inf_ball_le (f.act (ball 0)) s t

theorem len_colength {M : K.Mod a} (h : M ≤ ball 0) (p : 0 ≤ t) : len (ball 0) (M ⊔ ball t) = t * Nat.card a - len M (ball t) := by
  have := len_eq_of_le_left h (ball t)
  rw [len_ball_ball p] at this; linarith

end

variable {n : ℕ} {ι a b : Type} [Finite a] [Finite b] {C : ι → Chart n} {ε δ t : ℝ} {Q : Common C}

theorem Common.Mem.sup {A B : Family C a} (h : Q.Mem A) (k : Q.Mem B) : Q.Mem fun p y => A p y ⊔ B p y := by
  simp only [Lin.Sub.sup_eq_map]; exact Q.map _ (Q.inf (Q.comap _ h) (Q.comap _ k))

theorem Common.Mem.inter {A : b → Family C a} (h : ∀ k, Q.Mem (A k)) : Q.Mem fun p y => inter (A · p y) := by
  suffices ∀ s : Finset b, Q.Mem fun p y => s.inf (A · p y) from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using Q.const (⊤ : Q.F.Sub a)
  | cons k s _ ih => simpa using Q.inf (h k) ih

theorem Common.Mem.pow {A : Family C Unit} (h : Q.Mem A) (a) [Finite a] : Q.Mem fun p y => (A p y).pow a := Mem.inter fun _ => Q.comap _ h

theorem Common.NearMap.along {f : ∀ p, (C p).Pt → (C p).K.Map b a} {X} (h : Q.NearMap ε f) (k : Q.Near δ X) :
    Q.Near (ε + δ) fun p y => along (f p y) (X p y) := (h.comap _).sup (k.map _)

theorem Common.exists_inverse {f : Tuple C} (h : Q.NearMap ε fun p y => Bop.val (f p y)) (i : f.Above 0) (o : f.HasValuesOnCountablePart .univ) {θ} (z : 0 < t) (l : t ≤ θ)
    (s : ∀ p, θ - δ ≤ (C p).size θ (f p)) : ∃ g : Tuple C, (Q.NearMap (2 / t * δ + ε) fun p y => Bop.val (g p y)) ∧ g.Above (-t) ∧ g.HasValuesOnCountablePart .univ ∧
      ∀ p, (C p).size θ (g p * f p - 1) ≤ (θ + t) * (2 / t * δ) := by
  obtain ⟨S, -, c, o⟩ := o
  obtain ⟨U, -, u, e⟩ := exists_along_on (a := Unit) (b := Unit) c Set.countable_empty (by simp)
  choose g' on int d using fun p y => e (Bop.val (f p y)) ⊥ (o p y) (Class.bot _) t z
  choose g r using fun p y => exists_bop_val_eq_of_act_ball_le (int p y)
  obtain rfl : (fun p y => Bop.val (g p y)) = g' := funext₂ r
  have B p : Bdd fun y => len (f p y).lattice (ball θ) := bdd_len_of_twist θ fun y => by simpa using (twist θ).mono (i p y)
  have m p : ((C p).mean fun y => dist (Bop.val (g p y)).graph (along (Bop.val (f p y)) ⊥)) ≤ 2 / t * δ := by
    refine ((C p).mean.mono (g := fun y => 2 / t * (θ - len (f p y).lattice (ball θ))) fun y => (d p y).trans ?_).trans ?_
    · have := (len_mono_right (ball 0) (sup_le_sup_left (ball_le_ball l) (f p y).lattice)).trans_eq (len_colength (i p y) (z.le.trans l))
      simp only [sup_bot_eq, rk_bot, zero_add, sub_self, add_zero]; gcongr; simpa [Bop.lattice] using this
    · have := s p; have := B p
      simp; gcongr; simp only [Chart.size, Filling.lenIn, fun y => inf_eq_left.2 ((i p y).trans (ball_le_ball (neg_nonpos.2 zero_le_one)))] at *; linarith
  refine ⟨g, by simpa [NearMap] using (h.along ((Q.const ⊥).near.mono le_rfl (B := fun _ _ => ⊥) (by simp))).trans m, int, ⟨U, by simp, u, on⟩, fun p => ?_⟩
  have j y : ((g p * f p - 1) y).lattice ≤ ball (-t) := by
    simp only [Bop.lattice, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, _root_.map_sub, _root_.map_mul, _root_.map_one]
    exact (act_sub_le ..).trans (sup_le (by simpa [Bop.lattice] using (act_mono _ (i p y)).trans (int p y)) (by simpa using ball_le_ball (by linarith)))
  have := z.le.trans l
  grw [← m p]
  refine ((C p).mean.mono (g := fun y => (θ + t) * dist (Bop.val (g p y)).graph (along (Bop.val (f p y)) ⊥)) (fun y => ?_)).trans_eq (by simp)
  refine ((len_mono_left inf_le_left _ ((j y).trans_within (by simp))).trans (len_le_range (j y) (by linarith))).trans ?_
  rw [sub_neg_eq_add]; gcongr
  exact (rk_mono (le_sup_of_le_left (by simp; rfl))).trans (rk_le_dist_along ..)

theorem exists_countable_perm (g : Equiv.Perm Site) {S : Set Site} (c : S.Countable) :
    ∃ (h : Equiv.Perm Site) (T : Set Site), T.Countable ∧ (∀ s ∉ T, h s = s) ∧ ∀ s ∈ S, (g⁻¹ * h) s = s := by
  classical
  exact ⟨.ofSubtype (g.subtypePerm (p := fun x => ∃ s ∈ S, g.SameCycle s x) (by simp)), {x | ∃ s ∈ S, g.SameCycle s x},
    (c.biUnion fun s _ => Set.countable_range fun k : ℤ => (g ^ k) s).mono fun _ h => by simpa [Equiv.Perm.SameCycle] using h,
    fun s h => Equiv.Perm.ofSubtype_apply_of_not_mem _ h, fun s h => Equiv.Perm.inv_eq_iff_eq.2 (Equiv.Perm.ofSubtype_subtypePerm_of_mem _ ⟨s, h, .rfl⟩)⟩

theorem Common.exists_flip {J : Type} [Finite J] {A : J → Family C a} (h : ∀ j, Q.Near ε (A j)) (o : ∀ j, ∃ S : Set Site, S.Countable ∧ ∀ p y, On S (A j p y)) (e : 0 < ε) (g) :
    ∃ Θ, Hall.Unimodular Θ ∧ IsPacking Θ ∧ ∀ j p, ((C p).mean fun y => dist (turn (Q.emb p Θ) (A j p y)) (GaussianFoundations.perm g (A j p y))) ≤ 3 * ε := by
  choose B m near using h
  choose S c o using o
  obtain ⟨h, T, cT, fix, same⟩ := exists_countable_perm g (Set.countable_iUnion c)
  obtain ⟨Θ, -, -, u, k, l⟩ := Q.flip (B := fun p y => .pi (B · p y)) (Mem.inter fun j => Q.comap _ (m j)) cT Set.countable_empty (by simp) fix ε e
  refine ⟨Θ, u, k, fun j p => ((C p).mean.mono (g := fun y => 2 * dist (A j p y) (B j p y) +
    dist (turn (Q.emb p Θ) (.pi (B · p y))) (GaussianFoundations.perm h (.pi (B · p y)))) fun y => ?_).trans (by grw [Weight.map_add, Weight.const_mul, near, l]; linarith)⟩
  replace k := k.hom (Q.emb p).toHom
  have x : (Lin.Sub.pi (B · p y)).map (.pull (j, ·)) = B j p y := by simp
  have d := dist_map_le (.pull (j, ·)) (turn (Q.emb p Θ) (.pi (B · p y))) (GaussianFoundations.perm h (.pi (B · p y)))
  have t (X : (C p).K.Sub (J × a)) : (turn (Q.emb p Θ) X).map (.pull (j, ·)) = turn (Q.emb p Θ) (X.map (.pull (j, ·))) := by
    obtain ⟨f, e : f.graph = Q.emb p Θ, -⟩ := Filling.FilledFibreForms.exists_dist_turn k
    have m {c : Type} [Finite c] (X : (C p).K.Sub c) z : z ∈ turn f.graph X ↔ ∃ x ∈ X, (fun i => f (fun _ => x i) ()) = z := by
      simp [mem_turn, Lin.Map.mem_graph, funext_iff, Unique.forall_iff]
    ext; simp only [← e, Lin.Sub.mem_map, m]; simp
  rw [t, ← Hom.map_map, x] at d
  rw [show GaussianFoundations.perm g (A j p y) = GaussianFoundations.perm h (A j p y) by
    rw [← mul_inv_cancel_left g h, perm_mul, On.fixed (o j p y) fun s m => same s (Set.mem_iUnion_of_mem j m)]]
  grw [dist_triangle4 _ (turn (Q.emb p Θ) (B j p y)) (GaussianFoundations.perm h (B j p y)), dist_turn k]
  simp only [Emb.dist_eq, dist_comm (B j p y)]; linarith

variable (Q) in
def Common.rational [Q.Full] : Rational C where
  F := Q.F
  emb := Q.emb
  scales := Q.scales
  Near ε f := Q.NearMap (ε / 2) fun p y => Bop.val (f p y)
  mono h l := h.mono (by gcongr)
  add h k := by simpa [add_div] using h.add k
  mul h k := (h.comp k).mono (add_div ..).ge (by simp; intros; rfl)
  perm g h := (h.perm g).mono le_rfl (by simp [Bop.val_perm])
  size_le h i p q θ l := by
    simp only [Chart.size, Filling.lenIn, fun p y => inf_eq_left.2 ((i p y).trans (ball_le_ball (neg_nonpos.2 zero_le_one)))]
    exact (h.length_le i p q (one_pos.trans_le l)).trans_eq (by congr 1; ring)
  flip _ _ ε e := ⟨2 * (ε / 3), by positivity, fun f g h => by
    simpa [Bop.val_perm, mul_div_cancel₀] using exists_flip (h · |>.1) (fun j => (h j).2.imp fun _ => And.right) (by positivity) g⟩
  const c e _ p := (Q.const c).near.mono (half_pos p).le fun _ _ => (e ..).symm
  inverse θ p ε e := by
    obtain ⟨t, z, l, k⟩ : ∃ t > 0, t ≤ θ ∧ t ≤ ε := ⟨min θ ε, by positivity, by simp⟩
    have small {f : ℝ → ℝ} (c : Continuous f) (h : f 0 = 0) : ∀ᶠ δ in nhds 0, f δ ≤ ε / 2 := (c.tendsto' 0 0 h).eventually_le_const (half_pos e)
    obtain ⟨δ, d, u, v⟩ := ((small (f := fun δ => 2 / t * δ + δ / 2) (by fun_prop) (by simp)).and
      (small (f := fun δ => (θ + t) * (2 / t * δ)) (by fun_prop) (by simp))).exists_gt
    refine ⟨δ, d, fun f h i o s => ?_⟩
    obtain ⟨g, a, b, c, r⟩ := exists_inverse h i o z l s
    exact ⟨g, a.mono u, fun p y => (b p y).trans (by gcongr), c, fun p => (r p).trans (v.trans (half_le_self e.le))⟩

end SteinbergForms.Canonical
