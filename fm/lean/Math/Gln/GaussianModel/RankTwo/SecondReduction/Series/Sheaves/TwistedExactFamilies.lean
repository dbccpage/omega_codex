import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.ExactFamilies
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.SubmodulesOverSubfield

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter ValuedField

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {ι : Type} [Finite ι] {Φ : HugePrime Q W} {θ t ρ : ℝ} {u : Posn} {R : Posn → Φ.Star.Mod ι} {S A : Set Site}

theorem rel_lat_graph_sup {K : Lin} [Tensor K] [ValuedField K] {f : K.Map ι ι} (e : f.act (ball 0) ≤ ball 0) (q : 0 ≤ θ) {x y} :
    (lat f.graph ⊔ ball θ).Rel x y ↔ x ∈ (ball 0 : K.Mod ι) ∧ y - sub.onMap f x ∈ (ball θ : K.Mod ι) := by
  have k {s x} (m : x ∈ (ball s : K.Mod ι)) : sub.onMap f x ∈ (ball s : K.Mod ι) :=
    (show f.act (ball s) ≤ ball s by grw [act_ball, e]; simp) ((mem_act f).2 ⟨x, m, rfl⟩)
  have b (s x y) : (ball s : K.Mod (ι ⊕ ι)).Rel x y ↔ x ∈ (ball s : K.Mod ι) ∧ y ∈ (ball s : K.Mod ι) := by rw [← ball_prod, rel_prod]
  refine ⟨fun h => ⟨((b ..).1 ((sup_le (lat_le_ball f.graph) (ball_le_ball q)) h)).1, ?_⟩, fun h => ?_⟩
  · obtain ⟨v, m, w, n, e⟩ := Lin.Sub.mem_sup.1 h
    obtain rfl := eq_sub_of_add_eq e
    replace n := (b ..).1 (mem_iff_rel.1 n)
    have : sub.onMap f (x - fun i => w (.inl i)) = y - fun i => w (.inr i) := Lin.Map.mem_graph.1 (sub.map_graph (f := f) ▸ lat_le_sub f.graph m)
    convert sub_mem n.2 (k n.1) using 1; rw [map_sub] at this; grind
  · have a : (lat f.graph).Rel x (sub.onMap f x) := rel_inf.2 ⟨by simp, (b ..).2 ⟨h.1, k h.1⟩⟩
    simpa using Lin.Sub.Rel.add (le_sup_left (a := lat f.graph) (b := ball θ) a) (le_sup_right (a := lat f.graph) ((b θ 0 _).2 ⟨zero_mem _, h.2⟩))

def jump (t s : ℝ) : L.Sub Unit := if s < t then ⊥ else ⊤

theorem Generator.act_jump (ϖ : Φ.Generator (jump t) ρ S) (l : |u.1| ≤ ρ) : (ϖ.map u).act (ball 0) = ball t := by
  refine le_antisymm (le_ball_iff_lead.2 fun s k => ?_) (by simpa [jump] using (ϖ.staircase t l).1)
  obtain ⟨r, a, b⟩ := exists_between k
  exact lead_eq_bot (by simpa [jump, b] using (ϖ.staircase r l).2) a

variable (Φ) in
class Generates : Prop where
  out {C : ℝ → L.Sub Unit} {d : ℝ} {A T : Set Site} (ρ) : Monotone C → (∀ t, Neutral (C t) ∧ On T (C t)) → (∀ t < 0, C t = ⊥) → C d = ⊤ →
    A.Countable → T.Countable → Disjoint A T → ∃ S, S.Countable ∧ Disjoint A S ∧ Nonempty (Φ.Generator C ρ S)

instance [Φ.Bounds] : Φ.Generates := ⟨Bounds.generator⟩

variable [Φ.Generates]

variable (Φ) in
theorem exists_generator_jump (p : 0 ≤ t) (ρ) (c : A.Countable) : ∃ S, S.Countable ∧ Disjoint A S ∧ Nonempty (Φ.Generator (jump t) ρ S) :=
  Generates.out (d := t) ρ (fun _ _ _ => by unfold jump; split_ifs <;> first | linarith | simp) (fun _ => by unfold jump; split_ifs <;> simp)
    (fun _ l => ite_eq_left (l.trans_le p)) (by simp [jump]) c Set.countable_empty (by simp)

private theorem Exact.exists_relation (r : Φ.Exact R) (p : 0 ≤ t) (q : 0 ≤ θ) : ∃ G : Posn → Φ.Star.Mod (ι ⊕ ι), Φ.Exact G ∧ ∀ u : Posn, |u.1| ≤ 1 →
    (G u).relImage (R u ⊔ ball θ) = twist t (R u) ⊔ ball θ ∧ (G u).relPreimage (R u ⊔ ball θ) = twist (-t) (R u ⊔ ball θ) ⊓ ball 0 := by
  obtain ⟨A, c, o⟩ := r.exists_lies
  obtain ⟨S, c, d, ⟨ϖ⟩⟩ := Φ.exists_generator_jump p 1 c
  refine ⟨_, (Exact.ball le_rfl).inf_inter (ϖ.exact 0 q) (fun i : ι => .pull (Sum.map (fun _ => i) fun _ => i)) q, fun u l => ?_⟩
  have y := Lies.compl (o u l) d.symm
  have k := r.le l; have e := ϖ.act_jump l; have o := ϖ.on_map u
  rw [add_zero]
  generalize ϖ.map u = f, R u = Y at *
  clear * - p q y k e o c
  have i := Gauss.act_each_ball (κ := ι) e
  have v (x y) : (ball 0 ⊓ inter fun i : ι => (lat f.graph ⊔ ball θ ⊔ ball θ).comap (.pull (Sum.map (fun _ => i) fun _ => i))).Rel x y ↔
      x ∈ (ball 0 : Φ.Star.Mod ι) ∧ y - sub.onMap (Gauss.each ι f) x ∈ (ball θ : Φ.Star.Mod ι) := by
    have h (i) := rel_lat_graph_sup (e.trans_le (ball_le_ball p)) q (x := fun _ => x i) (y := fun _ => y i)
    have a : (inter fun i : ι => (lat f.graph ⊔ ball θ).comap (.pull (Sum.map (fun _ => i) fun _ => i))).Rel x y ↔
        (lat (Gauss.each ι f).graph ⊔ ball θ).Rel x y := by
      rw [rel_lat_graph_sup (i.trans_le (ball_le_ball p)) q, mem_ball_iff, mem_ball_iff, ← forall_and, Lin.Sub.Rel, mem_inter]
      refine forall_congr' fun i => Iff.trans ?_ ((h i).trans (by simp [Gauss.each_apply, Pi.sub_def]))
      rw [Lin.Sub.mem_comap, Lin.Sub.Rel]; congr! 1; ext (_ | _) <;> simp
    rw [← rel_lat_graph_sup (i.trans_le (ball_le_ball p)) q, rel_inf, sup_right_idem, a, ← rel_inf, inf_eq_right.2 (sup_le (lat_le_ball _) (ball_le_ball q))]
  have b : Y ⊔ ball θ ≤ ball 0 := sup_le k (ball_le_ball q)
  constructor
  · have : twist t Y ⊔ ball θ = (Gauss.each ι f).act (Y ⊔ ball θ) ⊔ ball θ := by
      rw [act_each_eq_twist e c o (Class.sup _ y (lies_ball ..))]; simp [sup_assoc, p]
    rw [this]; ext z
    simp only [mem_relImage, v, Lin.Sub.mem_sup (Y := ball θ) (X := Lin.Map.act _ _), mem_act]
    exact ⟨fun ⟨x, m, _, h⟩ => ⟨_, ⟨x, m, rfl⟩, _, h, by simp⟩, by rintro ⟨_, ⟨x, m, rfl⟩, _, h, rfl⟩; exact ⟨x, m, b m, by simpa⟩⟩
  · rw [← preact_each_eq_twist e c o (Class.sup _ y (lies_ball ..))]; ext x
    simp only [mem_relPreimage, v, Lin.Sub.mem_inf, mem_preact]
    exact ⟨fun ⟨z, m, k, h⟩ => ⟨by simpa only [sub_sub_cancel] using sub_mem m (le_sup_right (a := Y) h), k⟩, fun h => ⟨_, h.1, h.2, by simp⟩⟩

protected theorem Exact.twist (r : Φ.Exact R) (p : 0 ≤ t) (q : 0 ≤ θ) : Φ.Exact fun u => twist t (R u) ⊔ ball θ :=
  let ⟨_, g, h⟩ := r.exists_relation p q; ((g.inf_comap r .fst q).map .snd).congr fun u l => by rw [← (h u l).1, inf_comm]; rfl

theorem Exact.twist_neg (r : Φ.Exact R) (p : 0 ≤ t) (q : 0 ≤ θ) : Φ.Exact fun u => twist (-t) (R u) ⊓ ball 0 ⊔ ball θ := by
  obtain ⟨_, g, h⟩ := r.exists_relation p (add_nonneg p q)
  refine ((g.inf_comap r .snd (add_nonneg p q)).map .fst).congr fun u l => ?_
  rw [inf_comm, ← relPreimage, (h u l).2, Hom.map_sup, twist_ball, neg_add_cancel_left, sup_comm, sup_inf_assoc_of_le _ (ball_le_ball q), sup_comm]

end RankTwoForms.Integers.HugePrime
