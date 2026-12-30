import Gln.GaussianModel.Foundations.Sheaves.Reduction.Maps
import Gln.GaussianModel.RankTwo.Planes.Directions
import Gln.GaussianModel.RankTwo.Planes.Degree.Defs
import Gln.GaussianModel.RankTwo.Planes.LegScaling

namespace RankTwoForms.Degree
open GaussianFoundations Maass Planes Lin.Sub Reduction Finset Filter Real
open Planes.Degree (infty_inf)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] {V : L.Div} {c ε θ : ℝ}

variable (V) in
def Lifts (u : L.Map ι κ) (u' : (Red V).Map ι κ) : Prop := red V u.graph ≤ u'.graph

namespace Lifts
variable {u : L.Map ι κ} {u' : (Red V).Map ι κ}

theorem ofMat (f : Mat ι κ) : Lifts V (.ofMat f) (.ofMat f) :=
  rel_le_iff.2 fun x y e => Lin.Map.rel_graph.2 (((Reduces.mat (φ := red V) f).rel_iff (by simp) x y).1 e)

theorem reduces (h : Lifts V u u') : Reduces (red V) u u' := ⟨u.graph, by simp, by simp [eq_of_le_of_rk_le h (by simp)]⟩

theorem comp {w : L.Map κ μ} {w'} (k : Lifts V w w') (h : Lifts V u u') : Lifts V (w.comp u) (w'.comp u') :=
  rel_le_iff.2 fun x y e => Lin.Map.rel_graph.2 (((k.reduces.comp h.reduces).rel_iff (by simp) x y).1 e)

theorem tuple [Finite α] {u : α → L.Map ι κ} {u' : α → _} (h : ∀ a, Lifts V (u a) (u' a)) : Lifts V (.tuple u) (.tuple u') := by
  simp only [Lifts, Lin.Map.graph_tuple]
  refine Finset.le_inf fun a i => ?_
  grw [inter, Finset.inf_le i, Lax.comap_le]; exact comap_mono _ (h a)

theorem pi [Finite α] {u : α → L.Map ι κ} {u' : α → _} (h : ∀ a, Lifts V (u a) (u' a)) : Lifts V (.pi u) (.pi u') := tuple fun a => (h a).comp (ofMat _)

theorem preimage (h : Lifts V u u') (A) : red V (u.preimage A) ≤ u'.preimage (red V A) := fun x m =>
  Lin.Map.mem_preimage.2 (h.reduces.mapsTo (by simp) x m)

end Lifts

theorem lenAt_twisted {U} {D : ι → L.Div} {f : Mat ι κ} {X : L.Sub ι} (d : U ⊓ V = 0) (l : ∀ i, |D i| ≤ U) (b : Bdl X) :
    (ddeg V - ddeg U) * rk (X.map f) + ht (X.map f) ≤ lenAt V f X + deg D (X ⊓ ker f) - deg D X := by
  obtain ⟨p, q⟩ := le_inf_iff.1 d.ge
  have h := deg_exact (.snd (D := D) (E := fun _ : κ => U - V)) (Bdl.map (f := .pair (1 : Mat ι ι) f) b)
  have e := deg_map_eq ((Mat.Integral.refl D).pair (.of_le (E := fun _ => U) f fun i _ => (le_abs_self _).trans (l i))) .fst b (by simp)
  rw [show (X.map (.pair (1 : Mat ι ι) f)).map .snd = X.map f by ext; simp, graph_inf_ker, deg_prod _ _ (by in_class) Bdl.bot,
    deg_bot, deg_const, deg, show Sum.elim D (fun _ : κ => U - V) = Sum.elim D (fun _ => U) + Sum.elim (fun _ => 0) fun _ => -V by
      ext1 (_ | _) <;> simp [sub_eq_add_neg],
    vol_add_of_disjoint (by simp [l, abs_of_nonneg p]) (by simp [q, abs_of_nonneg q]) d, map_sub] at h
  rw [deg] at e
  unfold lenAt; linarith

theorem zeros_le [Fintype α] {u : L.Map ι κ} {K : L.Sub ι} {A : L.Sub κ} {V : α → L.Div} {u' : ∀ a, (Red (V a)).Map ι κ} (m : u.Mor 0 fun _ => c • W.infty)
    (o : 0 ≤ c) (v : ∀ a, Modulus W (V a)) (dis : Pairwise fun a b => V a ⊓ V b = 0) (l : ∀ a, Lifts (V a) u (u' a)) (k : Bdl K) (b : Bdl A) :
    ∑ a, ddeg (V a) * (exc (u.image K) A - exc ((u' a).image (red (V a) K)) (red (V a) A)) ≤ c * exc (u.image K) A + ht K + ht A - ht (u.image K ⊔ A) := by
  have p : 0 ≤ c • W.infty := fun z => mul_nonneg o (W.rat.div_nonneg _ z)
  have d a : c • W.infty ⊓ V a = 0 := by
    obtain rfl | o := o.eq_or_lt
    · simpa using (v a).nonneg
    · simpa [o.ne'] using smul_inf_smul o.le (infty_inf ((v a).smul (inv_pos.2 o)))
  have e : ddeg (c • W.infty) = c := by simp
  generalize c • W.infty = U at *
  have q a := (v a).nonneg
  let Γ := K.comap .fst ⊓ u.graph
  have g : Bdl Γ := Bdl.inf (Bdl.comap k) m.bundle_graph₃
  have h := lenAt_twisted (D := Sum.elim (Sum.elim (0 : ι → L.Div) fun _ : κ => U) fun _ : κ => U) (f := Mat.snd.comp .fst + .snd)
    (inf_sum_eq_zero (s := univ) p fun a _ => d a) (by simp [p, abs_of_nonneg p]) (Bdl.prod g b)
  have r a : lenAt (V a) (Mat.snd.comp .fst + .snd) (Γ.prod A) ≤ ddeg (V a) * rk ((u' a).image (red (V a) K) ⊔ red (V a) A) := by
    have := divisor_degree_nonneg (q a)
    rw [← mul_rk_map_red (q a), Lax.map_prod]
    gcongr
    rintro _ ⟨x, h, rfl⟩
    obtain ⟨h, h'⟩ := mem_prod.1 h
    replace h := Lax.inf_le _ _ _ h
    exact mem_sup.2 ⟨_, ⟨_, ⟨Lax.comap_le _ _ _ h.1, l a h.2⟩, rfl⟩, _, h', by simp⟩
  have c : Bdl (Γ.prod A ⊓ ker (Mat.snd.comp .fst + .snd)) := by in_class
  rw [lenAt_sum _ _ (fun a _ => q a) (dis.set_pairwise _), map_fibre, deg_prod _ _ g b, (IsMor.restrict m g inf_le_right).deg_eq,
    show Γ.map .fst = K by ext; rw [mem_map_fst]; simpa [Γ, Lin.Sub.Rel, Lin.Map.mem_graph] using fun _ => ⟨_, rfl⟩] at h
  grw [sum_le_sum fun a _ => r a, deg_le_map (Mat.Integral.fst.comp .fst) c ?_] at h
  · have := ht_nonneg (Bdl.map (f := Mat.fst.comp .fst) c)
    simp only [map_sum, deg_zero, deg_const, show Γ.map .snd = u.image K from rfl, e] at h
    simp only [exc, Spec.rk_eq, sub_sub_sub_cancel_right, mul_sub, sum_sub_distrib, ← sum_mul]
    linarith
  · intro x h e
    have := Lin.Map.mem_graph.1 (mem_prod.1 h.1).1.2
    have := h.2
    simp_all [funext_iff, eq_comm (a := (0 : L.M))]

variable (W) in
structure Depth where
  t : Leg
  V : L.Div
  modulus : Modulus W V

variable (W) in
def mostly : Filter (Depth W) where
  sets := {s | ∃ C, ∀ (t : Leg) (S : Finset RayPrime) (V : _ → L.Div) (m : ∀ j, Modulus W (V j)), (S : Set RayPrime).Pairwise (fun j k => V j ⊓ V k = 0) →
    (∀ j ∈ S, ⟨t, V j, m j⟩ ∉ s) → ∑ j ∈ S, ddeg (V j) ≤ C * t}
  univ_sets := ⟨0, by simp +contextual [← eq_empty_iff_forall_notMem]⟩
  sets_of_superset := fun ⟨C, H⟩ l => ⟨C, fun t S V m d h => H t S V m d fun j i e => h j i (l e)⟩
  inter_sets {s _} := fun ⟨C, H⟩ ⟨C', H'⟩ => ⟨C + C', fun t S V m d h => by
    classical
    rw [← sum_filter_add_sum_filter_not S fun j => ⟨t, V j, m j⟩ ∉ s, add_mul]
    exact add_le_add (H t _ V m (d.mono (filter_subset ..)) (by simp)) (H' t _ V m (d.mono (filter_subset ..)) (by grind))⟩

theorem mostly_le {f : Depth W → ℝ} (C) (e : 0 < ε) (H : ∀ (t : Leg) (J : Type) [Fintype J] (V : J → L.Div) (m : ∀ j, Modulus W (V j)),
    Pairwise (fun j k => V j ⊓ V k = 0) → ∑ j, ddeg (V j) * f ⟨t, V j, m j⟩ ≤ C * t) : ∀ᶠ x in mostly W, f x ≤ ε :=
  ⟨C / ε, fun t S V m d h => by
    grw [div_mul_eq_mul_div, le_div_iff₀ e, ← H t S (V ·) (m ·) (d.subtype _ _), sum_mul, ← sum_coe_sort S]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_of_not_ge (h j j.2)) (m j).pos.le⟩

variable {P : Depth W → Prop}

theorem exists_deep : (∀ᶠ x in mostly W, P x) → ∃ C, ∀ x, C * x.t < ddeg x.V → P x := fun ⟨C, H⟩ => ⟨C, fun x l => by_contra fun n =>
  l.not_ge (by simpa using H x.t {Classical.arbitrary _} (fun _ => x.V) (fun _ => x.modulus) (by simp) fun _ _ => n)⟩

theorem eventually_prime (H : ∀ᶠ x in mostly W, P x) (k : 0 < θ) : ∀ᶠ p in cofinite, ∀ t : Leg, P ⟨t, power W p (t * θ), modulus_power (mul_pos t.pos k)⟩ := by
  obtain ⟨C, H⟩ := exists_deep H
  filter_upwards [(tendsto_divisorDegree_power W k).eventually_gt_atTop C] with p l t using H _ (by simp only [← smul_power, map_smul, smul_eq_mul]; nlinarith [t.pos])

theorem exists_prime (H : ∀ᶠ x in mostly W, P x) (t : Leg) (k : 0 < θ) (b : ℝ) :
    ∃ p : RayPrime, b ≤ p ∧ P ⟨t, power W p (t / p * θ), modulus_power (mul_pos (div_pos t.pos (prime_pos p)) k)⟩ := by
  obtain ⟨C, H⟩ := H
  obtain ⟨S, -, m, le⟩ := exists_weight_bound₂ W (tendsto_prime.eventually_ge_atTop b) (mul_pos t.pos k) (C * t + 1)
  have d p := mul_pos (div_pos t.pos (prime_pos p)) k
  by_contra! n
  have := H t S _ (fun p => modulus_power (p := p) (d p)) (fun p _ q _ => power_inf (d p).le (d q).le) fun p i => n p (m p i)
  simp only [div_mul_eq_mul_div] at this
  linarith

attribute [irreducible] mostly

end RankTwoForms.Degree
