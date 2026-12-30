import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.Defs

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square Planes Cells
open Maass.Reduction.ValuationRanks.Valuations (pol HasValue)
open Lin.Map (ofMat)

variable {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {θ D D' : ℝ}

namespace Cells

def triple {L : Lin} (R : L.Sub (ι ⊕ κ)) (R' : L.Sub (κ ⊕ μ)) : L.Sub (ι ⊕ (κ ⊕ μ)) := R.comap (.prod 1 .fst) ⊓ R'.comap .snd

@[simp] theorem rel_triple {L : Lin} {R : L.Sub (ι ⊕ κ)} {R' : L.Sub (κ ⊕ μ)} {x y} :
    (triple R R').Rel x y ↔ R.Rel x (fun k => y (.inl k)) ∧ R'.Rel (fun k => y (.inl k)) fun k => y (.inr k) := by simp [triple, mem_iff_rel]

theorem triple_map {L : Lin} (R : L.Sub (ι ⊕ κ)) (R' : L.Sub (κ ⊕ μ)) : (triple R R').map (.prod 1 .snd) = R'.relComp R :=
  le_antisymm (map_le_iff.2 (rel_le_iff.2 fun x y h => by simpa using ⟨_, rel_triple.1 h⟩)) <| rel_le_iff.2 fun x z h =>
    have ⟨y, h⟩ := rel_relComp.1 h
    ⟨Sum.elim x (Sum.elim y z), rel_triple.2 h, by simp⟩

theorem corank_triple {L : Lin} [Ranked L] (R : L.Sub (ι ⊕ κ)) (R' : L.Sub (κ ⊕ μ)) :
    exc ⊤ (triple R R') = exc ⊤ R + exc ⊤ R' - exc ⊤ (R.map .snd ⊔ R'.map .fst) := by
  have c {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (g : Mat κ ι) (X : L.Sub κ) (h : ∀ x : κ → L.M, f.app (g.app x) = x) :
      exc ⊤ X = Nat.card ι - rk (X.comap f) := by rw [rk_comap, show map f ⊤ = ⊤ from top_unique fun x _ => ⟨_, mem_top, h x⟩, sub_sub_cancel]
  have e : (R.map .snd ⊔ R'.map .fst).comap (Mat.fst.comp .snd : Mat (ι ⊕ (κ ⊕ μ)) κ) = R.comap (.prod 1 .fst) ⊔ R'.comap .snd := by
    refine le_antisymm (fun w h => ?_) (sup_le (fun _ h => mem_comap.2 (le_sup_left (b := R'.map .fst) ⟨_, mem_comap.1 h, by simp⟩))
      fun _ h => mem_comap.2 (le_sup_right (a := R.map .snd) ⟨_, mem_comap.1 h, by simp⟩))
    obtain ⟨y, a, y', b, e⟩ := mem_sup.1 (mem_comap.1 h)
    obtain ⟨x, a⟩ := mem_map_snd.1 a; obtain ⟨z, b⟩ := mem_map_fst.1 b
    refine mem_sup.2 ⟨Sum.elim x (Sum.elim y fun k => w (.inr (.inr k)) - z k), by simpa using! a, Sum.elim (fun i => w (.inl i) - x i) (Sum.elim y' z), by simpa using! b, ?_⟩
    simpa [funext_iff] using e
  rw [c (.prod 1 .fst : Mat (ι ⊕ (κ ⊕ μ)) _) (.prod 1 .inl) R (by simp [funext_iff]), c (.snd : Mat (ι ⊕ (κ ⊕ μ)) _) .inr R' (by simp),
    c (Mat.fst.comp .snd : Mat (ι ⊕ (κ ⊕ μ)) _) (Mat.inr.comp .inl) (_ ⊔ _) (by simp), e, excess_of_ge₂ le_top, rk_top, triple]
  linarith [rk_sup_add_inf (R.comap (.prod 1 .fst : Mat (ι ⊕ (κ ⊕ μ)) _)) (R'.comap .snd)]

variable {K : Lin} [Tensor K] [ValuedField K] {a : K.Map ι κ}

theorem exists_redMod (h : a.act (ball 0) ≤ ball 0) (d : 0 < D) : ∃ a', HasValue (redMod D).toSpec a a' := by
  refine Reduction.ValuationRanks.Valuations.exists_value (le_trans ?_ (pol_le_iff.2 h))
  simp only [Reduction.ValuationRanks.Valuations.pol_eq]
  exact sub_le_sub_left ((rk_map_red_le_test _ _ d).trans (test_eq_rk _ _ d).le) _

theorem fibMod_raiseMod_redMod (X : K.Sub ι) (d : 0 < D') (l : D' ≤ D) : fibMod D' (raiseMod (redMod D X)) = redMod D' X := by
  rw [raiseMod_redMod _ (d.trans_le l), fibMod_sup (lat_le_ball _), (fibMod_eq_bot d).2 (inf_le_left.trans (ball_le_ball l))]; simp

theorem fibMod_raiseMod_map (V : (K.Red D).Sub ι) (f : Mat ι κ) (d : 0 < D') (l : D' ≤ D) :
    fibMod D' (raiseMod (V.map f)) = (fibMod D' (raiseMod V)).map f := by
  rw [raiseMod_map _ _ (d.trans_le l), fibMod_sup (map_le_ball _ (by simp)), (fibMod_eq_bot d).2 (inf_le_left.trans (ball_le_ball l)), fibMod_map _ (by simp)]; simp

end Cells

namespace HugePrime
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  {Φ : HugePrime Q W} {S : Set Site} {p : RayPrime}

section
variable {V : (Φ.Star.Red D).Sub ι} {f : Mat ι κ}

theorem Germ.keeps {Z} (z : Φ.Germ S V Z) (h : ∀ θ > 0, (Φ.gauge S p).LeUpToNegligibleRank (fun _ => ⊤) fun s => (reduced θ Z s).map f) : Φ.Keeps S p f V :=
  ⟨Z, _, z, z.map f, fun θ t => (h θ t).mono (fun _ => le_top) fun _ => le_rfl⟩

variable (d : 0 < D)
include d

theorem Keeps.top_le {Z} (k : Φ.Keeps S p f V) (z : Φ.Germ S V Z) (e : V.map f = ⊤) (t : 0 < θ) :
    (Φ.gauge S p).LeUpToNegligibleRank (fun _ => ⊤) fun s => (reduced θ Z s).map f := (k.le d z germ_top e.ge t).mono (by simp) fun _ => le_rfl

theorem Keeps.map {g : Mat κ μ} {h} (k : Φ.Keeps S p h V) (f : Mat ι κ) (e : V.map h = ⊤) (c : ∀ {M : Type} [AddCommGroup M] (x : ι → M), g.app (f.app x) = h.app x) :
    Φ.Keeps S p g (V.map f) := by
  have ⟨Z, _, z, _⟩ := k
  exact (z.map f).keeps fun θ t => (k.top_le d z e t).trans (((z.map_le d (z.map f) le_rfl).map g).mono
    (fun _ _ ⟨x, m, e⟩ => ⟨_, ⟨x, m, rfl⟩, (c x).trans e⟩) fun _ => le_rfl)

theorem Keeps.shallower (k : Φ.Keeps S p f V) (e : V.map f = ⊤) (q : 0 < D') (l : D' ≤ D) : Φ.Keeps S p f (fibMod D' (raiseMod V)) :=
  have ⟨_, _, z, _⟩ := k
  (z.shallower d q l).keeps fun _ t => (k.top_le d z e t).mono (fun _ => le_rfl) fun _ => by unfold reduced; gcongr; exact le_sup_left

theorem Keeps.triple {R : (Φ.Star.Red D).Sub (ι ⊕ κ)} {R' : (Φ.Star.Red D).Sub (κ ⊕ μ)} (k : Φ.Keeps S p .fst R) (k' : Φ.Keeps S p .fst R')
    (e : R.map .fst = ⊤) (l : R.map .snd ≤ R'.map .fst) : Φ.Keeps S p .fst (triple R R') := by
  have ⟨Z, _, z, _⟩ := k; obtain ⟨Z', Y, z', y, k'⟩ := k'
  obtain ⟨X, x⟩ : Φ.germs S d (Cells.triple R R') := (Φ.germs S d).inf ((Φ.germs S d).comap ⟨Z, z⟩) ((Φ.germs S d).comap ⟨Z', z'⟩)
  refine x.keeps fun θ t => ?_
  have le : (Φ.gauge S p).LeUpToNegligibleRank (reduced θ X) fun s => Cells.triple (reduced θ Z s) (reduced θ Z' s) :=
    (x.map_le d z (map_le_iff.2 inf_le_left)).le_comap.le_inf (x.map_le d z' (map_le_iff.2 inf_le_right)).le_comap
  have c := (y.corankTendsto_of_germ d).congr ((k' θ t).mono (fun _ => le_rfl) fun _ => le_sup_right) ((z.map_le d y l).sup_le (z'.map_le d y le_rfl))
  replace le := le.symm (x.corankTendsto_of_germ d) (by
    simpa only [Gauge.CorankTendsto, corank_triple, sup_eq_right.2 l, mul_sub, mul_add] using (Tendsto.add (z.corankTendsto_of_germ d) (z'.corankTendsto_of_germ d)).sub c)
  refine (k.top_le d z e t).trans (((Gauge.LeUpToNegligibleRank.rfl.le_inf ((z.map_le d y l).trans (k' θ t)).le_comap).map .fst).trans ((le.map .fst).mono (fun s u m => ?_) fun _ => le_rfl))
  simp only [mem_map_fst, rel_inf, rel_comap_snd] at m ⊢
  obtain ⟨v, a, w, b⟩ := m
  exact ⟨Sum.elim v w, rel_triple.2 ⟨a, b⟩⟩

end

namespace IntegralOn
variable {a a' : Φ.Star.Map ι κ} {b : Φ.Star.Map κ μ}

theorem congr (h : Φ.IntegralOn S p a) (e : ∀ x, a x = a' x := by simp) : Φ.IntegralOn S p a' := Lin.Map.ext e ▸ h

protected theorem ofMat (f : Mat ι κ) : Φ.IntegralOn S p (ofMat f) := by
  refine ⟨by simpa using map_le_ball f le_rfl, fun d => ?_⟩
  rw [HasValue.ofMat (x := (redMod _).toSpec) f]
  convert (germ_top.keeps (Φ := Φ) (S := S) (p := p) (f := (1 : Mat ι ι)) fun _ _ => .of_le (by simp)).map (g := .fst) d (.pair 1 f) (by simp) (by simp)
  exact rel_ext fun x y => Lin.Map.rel_graph.trans ⟨fun e => ⟨x, mem_top, by simp [← e]⟩, fun ⟨z, _, e⟩ => by
    obtain ⟨rfl, k⟩ : z = x ∧ f.app z = y := by simpa [funext_iff] using e
    exact k⟩

protected theorem one : Φ.IntegralOn S p (1 : Φ.Star.Map ι ι) := (IntegralOn.ofMat 1).congr

protected theorem zero : Φ.IntegralOn S p (0 : Φ.Star.Map ι κ) := (IntegralOn.ofMat 0).congr

theorem mat_comp (h : Φ.IntegralOn S p a) (f : Mat κ μ) : Φ.IntegralOn S p ((ofMat f).comp a) := by
  refine ⟨by simpa using map_le_ball f h.act, fun d => ?_⟩
  obtain ⟨c, v⟩ := exists_redMod h.act d
  convert (h.keeps d).map (g := .fst) d (.prod 1 f) (by rw [v]; simp) (by simp)
  rw [v.mat_comp f, v]
  exact le_antisymm (rel_le_iff.2 fun x y e => ⟨Sum.elim x (c x), Lin.Map.rel_graph.2 rfl, by simp [← Lin.Map.rel_graph.1 e]⟩) (map_le_iff.2 (rel_le_iff.2 (by simp)))

protected theorem triple (h : Φ.IntegralOn S p a) (k : Φ.IntegralOn S p b) : Φ.IntegralOn S p (a.pair (b.comp a)) := by
  refine ⟨?_, fun d => ?_⟩
  · obtain ⟨_, v⟩ := exists_hasValue h.act; obtain ⟨_, w⟩ := exists_hasValue k.act
    exact act_le_ball (v.pair (w.comp v)) le_rfl
  obtain ⟨c, v⟩ := exists_redMod h.act d; obtain ⟨e, w⟩ := exists_redMod k.act d
  convert (h.keeps d).triple d (k.keeps d) (by rw [v]; simp) (by rw [w]; simp)
  rw [v.pair (w.comp v), v, w]
  refine rel_ext fun x y => ?_
  obtain ⟨y, z, rfl⟩ : ∃ u v, Sum.elim u v = y := ⟨_, _, Sum.elim_comp_inl_inr y⟩
  simp +contextual [Sum.elim_eq_iff]

theorem comp (k : Φ.IntegralOn S p b) (h : Φ.IntegralOn S p a) : Φ.IntegralOn S p (b.comp a) := ((h.triple k).mat_comp .snd).congr

theorem pair {b : Φ.Star.Map ι μ} (h : Φ.IntegralOn S p a) (k : Φ.IntegralOn S p b) : Φ.IntegralOn S p (a.pair b) :=
  (((IntegralOn.one.triple h).triple (k.comp (.ofMat .fst))).mat_comp (.prod .snd 1)).congr

theorem add (h : Φ.IntegralOn S p a) (k : Φ.IntegralOn S p a') : Φ.IntegralOn S p (a + a') := ((h.pair k).mat_comp (.fst + .snd)).congr

theorem neg (h : Φ.IntegralOn S p a) : Φ.IntegralOn S p (-a) := (h.mat_comp (-1)).congr

protected theorem sub (h : Φ.IntegralOn S p a) (k : Φ.IntegralOn S p a') : Φ.IntegralOn S p (a - a') := sub_eq_add_neg a a' ▸ h.add k.neg

theorem sum {α : Type*} {s : Finset α} {a : α → Φ.Star.Map ι κ} (h : ∀ i ∈ s, Φ.IntegralOn S p (a i)) : Φ.IntegralOn S p (∑ i ∈ s, a i) :=
  Finset.sum_induction _ _ (fun _ _ => add) .zero h

theorem of_coords (h : ∀ k, Φ.IntegralOn S p ((ofMat (.pull fun _ : Unit => k)).comp a)) : Φ.IntegralOn S p a := by
  classical
  have := Fintype.ofFinite κ
  refine (sum (s := .univ) fun k _ => (h k).mat_comp (.extend fun _ => k)).congr fun x => ?_
  ext k; simp [Finset.sum_apply, Function.extend_def]

theorem pi {a : μ → Φ.Star.Map ι κ} (h : ∀ i, Φ.IntegralOn S p (a i)) : Φ.IntegralOn S p (.pi a) :=
  of_coords fun k => (((h k.1).comp (.ofMat (.pull (k.1, ·)))).mat_comp (.pull fun _ => k.2)).congr

end IntegralOn

variable (Φ S p ι) in
def integralRing : Subring (Φ.Star.Map ι ι) where
  carrier := {a | Φ.IntegralOn S p a}
  one_mem' := IntegralOn.one
  zero_mem' := IntegralOn.zero
  mul_mem' := IntegralOn.comp
  add_mem' := IntegralOn.add
  neg_mem' := IntegralOn.neg

namespace Divisor
variable {G : Φ.Star.Map ι κ} {H : Φ.Star.Map κ μ}

protected theorem one : Φ.Divisor S p (1 : Φ.Star.Map ι ι) := ⟨.one, fun _ h => h⟩

theorem comp (h : Φ.Divisor S p H) (g : Φ.Divisor S p G) : Φ.Divisor S p (H.comp G) :=
  ⟨h.1.comp g.1, fun i k => g.divide i (h.divide (by grw [act_comp, i, g.act]) k)⟩

theorem of_comp (k : Φ.Divisor S p (H.comp G)) (h : Φ.IntegralOn S p H) (g : Φ.IntegralOn S p G) : Φ.Divisor S p G := ⟨g, fun i a => k.divide i (h.comp a)⟩

theorem of_keeps {c : ℝ} (g : Φ.IntegralOn S p G) (l : G.submodulePreimage (ball c) ≤ ball 0) (k : ∀ᶠ D in atTop, Φ.Keeps S p .snd (redMod D G.graph)) : Φ.Divisor S p G := by
  refine ⟨g, fun {μ _ a} i h => ⟨i, fun {D'} q => ?_⟩⟩
  obtain ⟨D, k, le, big⟩ := (k.and ((eventually_ge_atTop D').and (eventually_ge_atTop (D' + c)))).exists
  have d := q.trans_le le
  obtain ⟨G', v⟩ := exists_redMod g.act d; obtain ⟨a', w⟩ := exists_redMod i d
  have swap {L : Lin} (R : L.Sub (ι ⊕ κ)) : R.map (.pair .snd .fst) = R.relSymm := le_antisymm (map_le_iff.2 fun x m => by simpa [mem_iff_rel] using m)
    (rel_le_iff.2 fun x y m => ⟨_, rel_relSymm.1 m, by simp⟩)
  have dom {L : Lin} (R : L.Sub (ι ⊕ κ)) : R.relSymm.map .fst = R.map .snd := by ext; simp only [mem_map_fst, mem_map_snd, rel_relSymm]
  replace k : Φ.Keeps S p .fst (redMod D G.graph).relSymm :=
    have ⟨Z, Y, z, y, k⟩ := k
    ⟨_, Y, swap _ ▸ z.map _, by rwa [dom], fun θ t => (k θ t).trans (by simpa only [swap, dom] using (z.map_le d (z.map (.pair .snd .fst)) le_rfl).map .fst)⟩
  replace h := h.keeps d
  rw [v] at k; rw [v.comp w] at h
  have e : (triple (G'.comp a').graph G'.graph.relSymm).map (.prod 1 .snd) = a'.graph ⊔ (G'.graph.comap .inl).map .inr := by
    rw [triple_map, ← relPreimage_bot]
    refine le_antisymm (rel_le_iff.2 fun x y m => mem_sup.2 ⟨Sum.elim x (a' x), Lin.Map.rel_graph.2 rfl, _, ⟨y - a' x, ?_, rfl⟩, by simp [funext_iff]⟩)
      (sup_le (rel_le_iff.2 (by simp)) (map_le_iff.2 fun x => by simp [mem_iff_rel]))
    simpa [sub_eq_zero] using m
  have z : fibMod D' (raiseMod (G'.graph.comap .inl)) = ⊥ := by
    rw [fibMod_eq_bot q, ← v, raiseMod_comap, raiseMod_redMod _ d]
    refine inf_le_left.trans (inf_le_left.trans (le_trans (b := G.submodulePreimage (ball D)) (fun x m => ?_) (by grw [ball_le_ball big]; simpa only [← preact_twist, twist_ball, add_zero] using (twist D').mono l)))
    obtain ⟨y, m, z, b, e⟩ := mem_sup.1 (mem_comap.1 m)
    obtain rfl := eq_sub_of_add_eq e
    rw [← ball_prod, Lin.Sub.mem_prod] at b
    have m : sub.onMap G (x - fun i => z (.inl i)) = -fun k => z (.inr k) := by simpa [Lin.Map.mem_graph, Pi.sub_def, Pi.neg_def] using! (Hom.map_graph sub (f := G)).le m.1
    rw [map_sub, sub_eq_iff_eq_add] at m
    rw [mem_preact, m]
    exact add_mem (neg_mem b.2) ((show G.act (ball D) ≤ ball D by grw [act_ball, g.act]; simp) (mem_act _ |>.2 ⟨_, b.1, rfl⟩))
  have r := ((h.triple d k (by simp) (by rw [dom]; intro _; simp only [mem_map_snd, Lin.Map.rel_graph]; exact fun ⟨_, e⟩ => ⟨_, e⟩)).map (g := .fst) d (.prod 1 .snd)
    (top_unique fun x _ => mem_map_fst.2 ⟨Sum.elim (G' (a' x)) (a' x), by simp⟩) (by simp)).shallower d (by simp [e, Lin.Sub.map_sup]) q le
  rwa [e, raiseMod_sup, fibMod_sup (by simp), fibMod_raiseMod_map _ _ q le, z, ← w, fibMod_raiseMod_redMod _ q le, Lin.Sub.map_bot, sup_bot_eq] at r

end Divisor
end HugePrime
end RankTwoForms.Integers
