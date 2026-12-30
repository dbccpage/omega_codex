import Gln.GaussianModel.RationalPoints.Construction.Configurations.Margins
import Gln.GaussianModel.RationalPoints.ProfileCalculus.AbelTheorem
import Gln.GaussianModel.RationalPoints.ProfileCalculus.KernelSlopes
import Gln.GaussianModel.Foundations.Slopes.FiniteProducts

noncomputable section
namespace GaussianFoundations.Points.Construction.WeightedConfiguration
open Finset Zeros.Spectrum Function
open Rules (mass comass)
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} {I : Type*} {s t : Finset I} {i : I} {F F' : I → Axis c} {G : Axis c}
  {x x' : I → Z → ℝ} {w δ b : I → ℝ} {ψ : I → I → Z → ℝ} {R : Set Site}

theorem const_states (F : I → Axis c) (s ψ) : c.C (states F s ψ) := c.C.finsetInf fun _ _ => c.C.finsetInf fun _ _ => Axis.const_Γ ..
theorem alg_ambient (F : I → Axis c) (s w x) : c.Alg (ambient F s w x) := c.Alg.finsetInf fun _ _ => by in_class

theorem on_states (h : ∀ i ∈ s, (F i).sites ⊆ R) : On R (states F s ψ) :=
  (On R).finsetInf fun j b => (On R).finsetInf fun i a => Axis.on_Γ _ (h j b) (Axis.on_K _ (h i a))

theorem on_ambient (h : ∀ i ∈ s, (F i).sites ⊆ R) : On R (ambient F s w x) := (On R).finsetInf fun i a => (On R).inf (Axis.on_K _ (h i a)) (Axis.on_T _ (h i a))

theorem ambient_congr (e : ∀ i ∈ s, F' i = F i) (k : ∀ i ∈ s, x' i = x i) : ambient F' s w x' = ambient F s w x := inf_congr rfl fun i a => by rw [e i a, k i a]

section
variable {S : Zeros.Spectrum Z} (g : WeightedConfiguration S I)

theorem alg_along (F : I → Axis c) (s x) : c.Alg (g.along F s x) := c.Alg.inf (c.alg_of_const (const_states ..)) (alg_ambient F s _ x)
theorem on_along (h : ∀ i ∈ s, (F i).sites ⊆ R) : On R (g.along F s x) := (On R).inf (on_states h) (on_ambient h)
theorem off_along (d : ∀ i ∈ s, Disjoint (F i).sites G.sites) : G.Off (g.along F s x) := ⟨g.alg_along F s x, g.on_along fun i a => (d i a).subset_compl_right⟩

theorem along_congr (e : ∀ i ∈ s, F' i = F i) (k : ∀ i ∈ s, x' i = x i) : g.along F' s x' = g.along F s x :=
  congrArg₂ _ (inf_congr rfl fun j b => inf_congr rfl fun i a => by rw [e i a, e j b]) (ambient_congr e k)

@[simp] theorem along_empty : g.along F ∅ x = ⊤ := by simp [along, states, ambient]

theorem states_insert [DecidableEq I] (d : ∀ j ∈ s, Disjoint (F j).sites (F i).sites) (h : ∀ j ∈ s, Smooth (g.ψ j i)) :
    states F (insert i s) g.ψ = states F s g.ψ ⊓ s.inf fun j => (F i).Γ ((F j).K (g.ψ j i)) := by
  have e (j) (m : j ∈ s) := (g.adj j i ▸ Axis.symm (d j m) (h j m).isOpen).symm
  refine eq_of_forall_le_iff fun X => ?_
  simp +contextual only [states, Finset.le_inf_iff, forall_mem_insert, e, le_inf_iff, g.self]
  simp; grind

end

theorem exists_new (F : I → Axis c) (s : Finset I) (w : ℝ) : ∃ G : Axis c, w ≤ G.width ∧ ∀ i ∈ s, Disjoint (F i).sites G.sites := by
  simpa using Axis.exists_wide c (s.countable_toSet.biUnion fun i _ => (F i).countable) w

variable [c.Spectral] {g : WeightedConfiguration c.spectrum I}

theorem states_extend (d : ∀ i ∈ s, Disjoint (F i).sites G.sites) (h : ∀ i ∈ s, c.spectrum.Divisor (x i)) (a : ℝ) :
    states (Option.elim' G F) s.insertNone (g.extend s x a).ψ = states F s g.ψ ⊓ s.inf fun i => G.Γ ((F i).K (x i)) := by
  classical
  rw [show s.insertNone = insert none (s.map .some) by ext (_ | _) <;> simp, states_insert _ (forall_mem_map.2 d) (forall_mem_map.2 fun i m => (h i m).smooth)]
  simp only [states, inf_map]; rfl

theorem along_extend (d : ∀ i ∈ s, Disjoint (F i).sites G.sites) (h : ∀ i ∈ s, c.spectrum.Divisor (x i)) (a : ℝ) :
    (g.extend s x a).along (Option.elim' G F) s.insertNone 0 = G.Γ (g.along F s x) ⊓ G.T (a + ∑ i ∈ s, comass (x i)) := by
  have o (i m) := (d i m).subset_compl_right
  have e (i m w) := G.Γ_const ((F i).const_T w) (Axis.on_T _ (o i m))
  rw [along, along, states_extend d h, G.Γ_inf, G.Γ_const (const_states ..) (on_states o)]
  refine eq_of_forall_le_iff fun X => ?_
  simp +contextual only [ambient, le_inf_iff, Finset.le_inf_iff, forall_mem_insertNone, G.Γ_finsetInf, G.Γ_inf, e]
  simp [extend]; grind

namespace Fits

theorem subset (f : Fits F s w x) (l : t ⊆ s) : Fits F t w x := ⟨fun i a j b => f.1 i (l a) j (l b), fun i a => f.2 i (l a), fun i a => f.3 i (l a)⟩

theorem extend {v : I → Z → ℝ} {φ a} (f : Fits F s (fun i => g.w i + mass (x i)) v) (d : ∀ i ∈ s, Disjoint (F i).sites G.sites) (h : c.spectrum.Divisor φ)
    (l : a + ∑ i ∈ s, comass (x i) + mass φ ≤ G.width) : Fits (Option.elim' G F) s.insertNone (g.extend s x a).w (Option.elim' φ v) := by
  refine ⟨?_, forall_mem_insertNone.2 ⟨h, f.2⟩, forall_mem_insertNone.2 ⟨l, f.3⟩⟩
  simp only [forall_mem_insertNone]
  exact ⟨⟨nofun, fun i a _ => (d i a).symm⟩, fun i a => ⟨fun _ => d i a, by simpa using f.1 i a⟩⟩

theorem update [DecidableEq I] {φ} (f : Fits F s w x) (d : ∀ j ∈ s, j ≠ i → Disjoint (F j).sites G.sites) (h : c.spectrum.Divisor φ)
    (l : w i + mass φ ≤ G.width) : Fits (update F i G) s w (update x i φ) := by
  refine ⟨fun j a k b n => ?_, fun j a => ?_, fun j a => ?_⟩ <;> simp only [update_apply] <;> split_ifs with p
  exacts [by grind, (d k b ‹_›).symm, d j a p, f.1 j a k b n, h, f.2 j a, p ▸ l, f.3 j a]

theorem indep (f : Fits F s w x) : Set.Pairwise s fun i j => Indep ((F i).K (x i) ⊓ (F i).T (w i + mass (x i))) ((F j).K (x j) ⊓ (F j).T (w j + mass (x j))) :=
  fun i a j b n => have := f.1 i a j b n; On.indep_compl (S := (F i).sites) (by in_class) (by in_class)

end Fits

theorem matched [DecidableEq I] {φ} (m : i ∈ s) (h : ∀ j ∈ s, Smooth (g.ψ j i)) (d : ∀ j ∈ s, j ≠ i → Disjoint (F j).sites (F i).sites)
    (d' : ∀ j ∈ s, j ≠ i → Disjoint (F j).sites G.sites) (p : Profile φ) (q : Profile (x i)) :
    Matched G (F i) φ (g.w i + mass (x i)) (g.along (update F i G) s (update x i (φ + x i))) (g.along F s x) ∧
    Matched G (F i) φ (g.w i + mass (x i)) (ambient (update F i G) s g.w (update x i (φ + x i))) (ambient F s g.w x) := by
  obtain ⟨s, n, rfl⟩ := DeterminantCycleExpansion.exists_insert m
  have ne : ∀ j ∈ s, j ≠ i := by grind
  replace h (j) (m : j ∈ s) := h j (by simp [m])
  replace d (j) (m : j ∈ s) := d j (by simp [m]) (ne j m)
  replace d' (j) (m : j ∈ s) := d' j (by simp [m]) (ne j m)
  have o (j m) := (d j m).subset_compl_right; have o' (j m) := (d' j m).subset_compl_right
  have e (j m) : update F i G j = F j := update_of_ne (ne j m) ..
  have amb : Matched G (F i) φ (g.w i + mass (x i)) (ambient (update F i G) (insert i s) g.w (update x i (φ + x i))) (ambient F (insert i s) g.w x) := by
    convert (Matched.K p q).inf_off (on_ambient (w := g.w) (x := x) o') (on_ambient o) using 1
    · rw [ambient, inf_insert, ← ambient, ambient_congr e fun j m => update_of_ne (ne j m) ..]
      simp only [update_self, p.mass_add q, add_comm (mass φ), add_assoc]
    · exact inf_insert
  have off {G : Axis c} (o : ∀ j ∈ s, (F j).sites ⊆ G.sitesᶜ) : G.Off (s.inf fun j => (F j).K (g.ψ j i)) :=
    G.Off.finsetInf fun j m => ⟨Axis.alg_K _ _, Axis.on_K _ (o j m)⟩
  have k : states (update F i G) s g.ψ = states F s g.ψ := inf_congr rfl fun j b => inf_congr rfl fun i a => by rw [e i a, e j b]
  refine ⟨?_, amb⟩
  rw [along, along, g.states_insert d h, g.states_insert (by simpa +contextual [e] using d') h, k]
  have l := amb.le
  convert (amb.inf (.Γ (off o') (off o))).inf_off (on_states (ψ := g.ψ) o') (on_states o) using 1 <;> rw [inf_left_comm, Axis.Γ_finsetInf]
  · rw [inf_eq_left.2 l.1, update_self, inf_congr rfl fun j m => by rw [e j m]]; ac_rfl
  · rw [inf_eq_left.2 l.2]; ac_rfl

variable [c.spectrum.Growth]

theorem rk_along_zero (r : g.Room s) (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i).sites (F j).sites) (h : ∀ i ∈ s, Smooth (x i))
    (l : ∀ i ∈ s, g.w i + mass (x i) ≤ (F i).width) : rk (g.along F s x) = rk (g.along F s 0) := by
  classical
  suffices ∀ t ⊆ s, rk (g.along F s (t.piecewise x 0)) = rk (g.along F s 0) by
    rw [← this s le_rfl, g.along_congr (fun _ _ => rfl) fun i => s.piecewise_eq_of_mem x 0]
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t n ih =>
    rw [insert_subset_iff]; rintro ⟨m, k⟩
    have := (matched (x := t.piecewise x 0) m (fun j a => (r.1 j a i m).smooth) (d · · i m) (d · · i m) (h i m).profile (by simp [n])).1.rk_eq (h i m)
      (by simpa [n] using l i m) (by simp [n]; linarith [l i m, (h i m).profile.mass_nonneg])
    simpa [n, piecewise_insert, ih k, (F i).width_pos.ne'] using this

theorem bundle_ambient (f : Fits F s w x) : Bdl (ambient F s w x) := Class.finsetInf _ fun i a => (F i).bundle_kernel_inf_truncation (f.2 i a).smooth _

theorem subquotient_along_ambient (f : Fits F s g.w x) : IsSubbundlePair (g.along F s x) (ambient F s g.w x) :=
  ⟨Bdl.inf (c.finiteHeight_of_const (const_states ..)) (bundle_ambient f), bundle_ambient f, inf_le_right⟩

theorem slopesLe_ambient (f : Fits F s w x) : SlopesLe 0 ⊥ (ambient F s w x) (-∑ i ∈ s, comass (x i)) := by
  rw [← sum_neg_distrib]
  refine SlopesLe.product_sub (fun i a => (F i).bundle_kernel_inf_truncation (f.2 i a).smooth _) f.indep fun i a => slopesLe_zero.2 fun X b _ l => ?_
  simpa using Axis.comass_mul_le (F := F i) (f.2 i a).smooth.isOpen b (by simpa using l.trans inf_le_left)

theorem slopesLe_along (f : Fits F s g.w x) : SlopesLe 0 ⊥ (g.along F s x) (-∑ i ∈ s, comass (x i)) := (slopesLe_ambient f).sub inf_le_right

theorem slopesGe_ambient (r : ∀ i ∈ s, δ i < w i) (f : Fits F s w x) (m : ∀ i ∈ s, c.spectrum.Margin (x i) (δ i) (b i)) :
    SlopesGe 0 ⊥ (ambient F s w x) (-∑ i ∈ s, comass (x i) - ∑ i ∈ s, b i) := by
  rw [← neg_add', ← sum_add_distrib, ← sum_neg_distrib]
  exact SlopesGe.product_sub (fun i a => (F i).bundle_kernel_inf_truncation (f.2 i a).smooth _) f.indep fun i a =>
    (F i).slopesGe_K (f.2 i a).smooth (m i a) (by linarith [r i a]) (f.3 i a)

theorem slopesLe_quot (r : g.Room s) (f : Fits F s g.w x) : SlopesLe 0 (g.along F s x) (ambient F s g.w x) (-∑ i ∈ s, comass (x i)) := by
  classical
  suffices ∀ t ⊆ s, h0 (g.along F s x) (ambient F s g.w x) (∑ i ∈ t, comass (x i)) ≤ 0 by simpa [slopesLe_iff (subquotient_along_ambient f)] using this s le_rfl
  intro t
  induction t using Finset.induction_on generalizing F x with
  | empty =>
    have n := c.C.neutral (const_states F s g.ψ)
    simpa [h0_neutral n (Class.top _) le_top] using h0_le_of_inf (subquotient_along_ambient f) ⟨n.1, Bdl.top, le_top⟩ le_top (inf_comm ..) 0
  | insert i t n ih =>
    rw [insert_subset_iff, sum_insert n]; rintro ⟨m, k⟩
    refine le_of_tendsto ((continuous_h0 (subquotient_along_ambient f)).continuousWithinAt (s := .Iio _)) (eventually_nhdsWithin_of_forall (a := _ + _) (s := .Iio (_ + _)) fun a
      (l : a < comass (x i) + ∑ i ∈ t, comass (x i)) => ?_)
    have dx := f.2 i m
    obtain ⟨y, dy, e, small, -⟩ := exists_divisor_low (c.spectrum.classOf (x i)) 0 (sub_pos.2 l)
    obtain ⟨R, sR, pR, le⟩ := c.spectrum.exists_principal_ge dy.test
    obtain ⟨R', sR', pR', q⟩ : ∃ R', Smooth R' ∧ c.spectrum.Principal R' ∧ R' + y = R + x i :=
      ⟨_, (sR.add dx.smooth).sub dy.smooth (le_add_of_le_of_nonneg (fun z => le_of_abs_le (le z)) dx.2), ((pR.fin.add dx.1).sub dy.1).principal
        (by simp [classOf_sub (pR.fin.add dx.1) dy.1, classOf_add pR.fin dx.1, e, pR.classOf]), sub_add_cancel ..⟩
    obtain ⟨G, wide, d⟩ := exists_new F s (g.w i + mass (x i) + mass R)
    have μ := congrArg mass q; have ν := congrArg comass q
    rw [sR'.test.mass_add dy.test, sR.test.mass_add dx.test] at μ
    rw [sR'.test.comass_add dy.test, sR.test.comass_add dx.test] at ν
    have f' := f.update (i := i) (fun j a _ => d j a) dy (by linarith [sR'.profile.mass_nonneg])
    have sm (j a) := (r.1 j a i m).smooth
    have d' : ∀ j ∈ s, j ≠ i → Disjoint (update F i G j).sites G.sites := by simp +contextual [d]
    have A := matched m sm (f.1 · · i m) (fun j a _ => d j a) sR.profile dx.profile
    have B := matched (x := update x i y) m sm (by simpa using d') d' sR'.profile (by simpa using dy.profile)
    simp only [update_self, update_idem, q] at B
    refine nonpos_of_mul_nonpos_right ?_ (F i).width_pos
    rw [← A.1.h0_eq sR pR wide (f.3 i m) A.2 (subquotient_along_ambient f), ← sub_add_cancel (a + _) (comass R'),
      B.1.h0_eq sR' pR' (by linarith) (by simpa using f'.3 i m) B.2 (subquotient_along_ambient f')]
    refine mul_nonpos_of_nonneg_of_nonpos G.width_pos.le ((h0_mono (subquotient_along_ambient f') ?_).trans (ih f' k))
    rw [sum_congr rfl fun j a => by rw [update_of_ne (ne_of_mem_of_not_mem a n)]]; linarith

end GaussianFoundations.Points.Construction.WeightedConfiguration
