import Gln.GaussianModel.RankTwo.Planes.BoundedLines.ReductionModIdeal
import Gln.GaussianModel.Foundations.Slopes.Morphism

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Lin.Sub Sheaf Reduction
variable {L K : Lin} [World L] [Ranked K] {ι κ : Type} [Finite ι] [Finite κ] {I : L.Sheaf Unit} {φ : Spec L K} {U V : L.Div} {d : L.Map Unit Unit}

theorem ideal_le_domain {f : L.Map ι κ} (m : f.Mor 0 fun _ => U) (p : 0 ≤ U) : (ideal U).pow ι ≤ (sheaf f.graph).map .fst := by
  let D : ι ⊕ κ → L.Div := Sum.elim (fun _ => U) fun _ => 0
  have h : height (sheaf f.graph ⊓ ideals D) = height ((ideal U).pow ι) := by
    have a := height_inf_ideals (V := fun _ : ι => U) (fun _ => p) (Bdl.top (L := L))
    have b := (m.add_const (-U)).deg_eq
    rw [sheaf_top, top_inf_eq, ideals_const] at a
    rw [a, height_inf_ideals (by simp [D, p]) m.bundle_graph₃]
    simp only [Pi.zero_apply, zero_add] at b
    rw [← b]; congr 2; funext k; cases k <;> simp [D]
  rw [← eq_of_le (F := (sheaf f.graph ⊓ ideals D).map .fst) (G := (ideal U).pow ι) ?_ (by simp [m.bundle_graph₃]) (h ▸ height_map_le ..)]
  · exact map_mono _ inf_le_left
  · exact map_le_iff.2 fun x h => by simpa [D] using fun i => mem_ideals.1 h.2 (.inl i)

def zeros (d : L.Map Unit Unit) : L.Sheaf Unit := (sheaf d.graph).map .snd

theorem height_zeros (b : Bdl d.graph) (h : Function.Injective d) : height (zeros d) = ht d.graph := by
  rw [zeros, height_map_sheaf _ b, show d.graph ⊓ ker .snd = ⊥ from le_bot_iff.1 fun x ⟨a, e⟩ => ?_]; · simp
  have e : (fun k => x (.inr k)) = 0 := by simpa using e
  have := (map_eq_zero_iff d h).1 ((Lin.Map.mem_graph.1 a).trans e)
  exact mem_bot.2 (funext (Sum.rec (congrFun this) (congrFun e)))

theorem coprime_of_len {F : L.Sheaf Unit} (s : sat I = ⊤) (h : height I ≤ len F (I.pow Unit)) : F ⊔ I = ⊤ :=
  eq_of_le le_top (by simp [s]) (by simpa [len] using h)

theorem rel_of_reduces {u u' w} (r : Reduces φ u u') (s : Reduces φ w fun x => x) (e : ∀ x, d (u x) = w x) (x) :
    (φ d.graph).Rel (u' x) x := (r.pair s).mapsTo (X := ⊤) (fun x _ => Lin.Map.rel_graph.2 (e x)) x (by simp)

namespace IsMod
variable (m : IsMod I φ)
include m

theorem coprime (s : sat I = ⊤) (b : Bdl d.graph) (h : 0 < height I → (φ d.graph).map .snd = ⊤) : zeros d ⊔ I = ⊤ := by
  refine coprime_of_len s ?_
  rw [zeros, ← m.rk_map _ b]
  obtain e | p := (height_nonneg I).eq_or_lt
  · simp [← e]
  · simp [h p]

theorem reduces (p : 0 < height I) {f : L.Map ι κ} (h : f.Mor 0 fun _ => U) (u : 0 ≤ U) (c : ideal U ⊔ I = ⊤) :
    ∃ g : K.Map ι κ, Reduces φ f g := by
  have e : (sheaf f.graph).map .fst ⊔ I.pow ι = ⊤ := top_le_iff.1 <| le_trans (by rw [← pow_sup, c, pow_top]) (sup_le_sup_right (ideal_le_domain h u) _)
  have k : Keeps φ .fst f.graph := le_of_mul_le_mul_left (by rw [m.rk_map _ h.bundle_graph₃, len, e]; simp [mul_comm]) p
  obtain ⟨g, r⟩ := k.reduces (u := f) (by simp)
  exact ⟨⟨g, _, r.rel_iff (R := f.graph) (by simp)⟩, r⟩

end IsMod

theorem IsMod.eq_zero (m : IsMod (zeros d) φ) (p : 0 < height (zeros d)) (b : Bdl d.graph) {g} (r : Reduces φ d g) (x) : g x = 0 := by
  have : (φ d.graph).map .snd = ⊥ := by simpa [← zeros.eq_1, p.ne'] using m.rk_map .snd b
  exact mem_bot.1 (this ▸ mem_map_snd.2 ⟨x, (r.rel_iff (by simp) _ _).2 rfl⟩)

theorem coprime_ideal (p : PosDiv V) (b : Bdl d.graph) (h : (red V d.graph).map .snd = ⊤) : zeros d ⊔ ideal V = ⊤ := by
  have := rk_map_red p .snd d.graph
  rw [h, eq_div_iff p.pos.ne', lenAt_eq_len p.nonneg _ b] at this
  exact coprime_of_len (sat_ideal _) (by rw [zeros, ← this, height_ideal p.nonneg]; simp)

theorem le_ht_of_pole (p : PosDiv V) (b : Bdl d.graph) (h : ∀ x, (red V d.graph).Rel 0 x) : ddeg V ≤ ht d.graph := by
  have a := rk_map_red p .fst d.graph
  have c := lenAt_liouville .fst V b
  have e := rk_exact .fst (red V d.graph)
  have l : rk ((⊥ : (Red V).Sub Unit).prod (⊤ : (Red V).Sub Unit)) ≤ rk (red V d.graph ⊓ ker .fst) := rk_mono fun x m => by
    have e := mem_bot.1 (mem_prod.1 m).1
    have : x = Sum.elim (0 : Unit → (Red V).M) fun k : Unit => x (.inr k) := funext (Sum.rec (congrFun e) fun _ => rfl)
    exact mem_inf.2 ⟨by rw [this]; exact h _, by simpa using e⟩
  have := ht_nonneg (X := d.graph ⊓ ker .fst) (by in_class)
  rw [eq_div_iff p.pos.ne'] at a
  simp only [Lin.Map.graph_total, rk_prod, rk_bot, rk_top, Spec.rk_eq, Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one, ht_top] at c e l
  nlinarith [p.pos]

end RankTwoForms.Planes.Bounded
