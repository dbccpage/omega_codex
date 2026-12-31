import Gln.Motives.AbelianVarieties.Shtukas.Model.FreeSpace
import Gln.GaussianModel.Foundations.Motives.Reductions.Layer

noncomputable section
namespace ShtukaTheory.Layer
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Lin.Sub Set Filter Topology Model

def leaves {α : Type*} : Formula α → ℝ
  | .var _ => 1
  | .inf p q => leaves p + leaves q
  | .sup p q => leaves p + leaves q

theorem leaves_pos {α : Type*} (p : Formula α) : 0 < leaves p := by induction p <;> simp only [leaves] <;> positivity

theorem leaves_rename {α β : Type*} (f : α → β) (p) : leaves (rename f p) = leaves p := by induction p <;> simp_all [leaves, rename]

theorem elim_eq_zero {α β M : Type*} [Zero M] {x : α → M} {y : β → M} : Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by simp [funext_iff]

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] [Locals L] {ι κ : Type} [Finite ι] [Finite κ] {v : L.Place}

theorem redAt_ker (a : ℝ) (f : Mat ι κ) : redAt v a (ker f) = ker f := by rw [redAt_comap f Neutral.bot, Lax.map_bot]

theorem antitoneOn_inf (r : RegularPlace v) (X Y : L.Sub ι) : AntitoneOn (fun a => rk (redAt v a X ⊓ redAt v a Y)) (Ioi 0) :=
  fun a (p : 0 < a) b (q : 0 < b) le => by
    have m := Integers.monotone_locDist v X Y le
    have s (a) := rk_sup_add_inf (redAt v a X) (redAt v a Y)
    simp only [r.locDist_eq p, r.locDist_eq q, dist_eq_rk, Spec.rk_eq] at m s ⊢
    linarith [s a, s b]

theorem antitoneOn_ker (r : RegularPlace v) (X : L.Sub ι) (f : Mat ι κ) : AntitoneOn (fun a => rk (redAt v a X ⊓ ker f)) (Ioi 0) := by
  simpa only [redAt_ker] using antitoneOn_inf r X (ker f)

structure Stair (E : ∀ a, (Loc v a).Sub ι) : Prop where
  down {a b : ℝ} (h : IsLayer a 0 b) : layerAt v h (E a) ≤ E b
  up {a s b : ℝ} (h : IsLayer a s b) : s + b = a → E b ≤ layerAt v h (E a)

theorem lower_map {a b : ℝ} (h : IsLayer a 0 b) (g : Mat ι κ) (Z : (Loc v a).Sub ι) : layerAt v h (Z.map g) = (layerAt v h Z).map g :=
  layerAt_map v h g (by simp [twistAt_eq_top h.pos'])

theorem Stair.map {E : ∀ a, (Loc v a).Sub ι} (t : Stair E) (g : Mat ι κ) : Stair fun a => (E a).map g where
  down h := (lower_map h g _).trans_le (map_mono g (t.down h))
  up h e := (map_mono g (t.up h e)).trans <| by
    rw [← layerAt_inf_top, ← layerAt_map v h g inf_le_right]; exact Lax.mono _ (map_mono g inf_le_left)

theorem layerAt_ker {a s b : ℝ} (h : IsLayer a s b) (e : s + b = a) (X : L.Sub ι) (f : Mat ι κ) :
    layerAt v h (redAt v a X ⊓ ker f) = redAt v b X ⊓ ker f := by
  rw [layerAt_inf v h _ (by simp [twistAt_eq_bot h.pos' e.ge]), ← redAt_ker a, layerAt_redAt, layerAt_redAt, redAt_ker]

theorem stair_ker (X : L.Sub ι) (f : Mat ι κ) : Stair fun a => redAt v a X ⊓ ker f where
  down {a b} h := (Lax.inf_le ..).trans_eq (by rw [← redAt_ker a, layerAt_redAt, layerAt_redAt, redAt_ker])
  up h e := (layerAt_ker h e X f).ge

theorem rk_halves {a : ℝ} (h : IsLayer (a + a) 0 a) (k : IsLayer (a + a) a a) (Z : (Loc v (a + a)).Sub ι) :
    rk (layerAt v h Z) + rk (layerAt v k Z) = 2 * rk Z := by
  have x := rk_layerAt v h Z
  have y := rk_layerAt v k Z
  rw [twistAt_eq_top h.pos' le_rfl, zero_add] at x
  rw [twistAt_eq_bot h.pos' le_rfl] at y
  simp at x y
  refine mul_left_cancel₀ h.pos.ne' ?_
  linear_combination x + y

def Rep (n : ℝ) (E : ∀ a, (Loc v a).Sub ι) : Prop := ∃ (κ μ : Type) (_ : Finite κ) (_ : Finite μ) (X : L.Sub κ) (f : Mat κ μ) (g : Mat κ ι),
  (Nat.card κ : ℝ) ≤ n ∧ ∀ a, E a = (redAt v a X ⊓ ker f).map g

namespace Rep
variable {m n : ℝ} {E E' : ∀ a, (Loc v a).Sub ι}

theorem red (X : L.Sub ι) : Rep (Nat.card ι) fun a => redAt v a X :=
  ⟨ι, Unit, ‹_›, inferInstance, X, 0, 1, le_rfl, fun a => by ext; simp⟩

theorem sup (h : Rep m E) (h' : Rep n E') : Rep (m + n) fun a => E a ⊔ E' a := by
  obtain ⟨κ, μ, _, _, X, f, g, c, e⟩ := h
  obtain ⟨κ', μ', _, _, X', f', g', c', e'⟩ := h'
  refine ⟨κ ⊕ κ', μ ⊕ μ', inferInstance, inferInstance, X.prod X', .pair (f.comp .fst) (f'.comp .snd), g.comp .fst + g'.comp .snd,
    by rw [Nat.card_sum]; push_cast; linarith, fun a => ?_⟩
  dsimp only
  rw [e, e', Lax.map_prod]
  ext x
  simp only [Lin.Sub.mem_sup, Lin.Sub.mem_map, mem_inf, Lin.Sub.mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.add_app, Mat.comp_app, Mat.pull_app,
    Mat.pair_app, elim_eq_zero]
  exact ⟨fun ⟨_, ⟨y, h, i⟩, _, ⟨z, h', j⟩, s⟩ => ⟨Sum.elim y z, ⟨⟨h.1, h'.1⟩, h.2, h'.2⟩, by rw [← s, ← i, ← j]; rfl⟩,
    fun ⟨z, ⟨x, k⟩, s⟩ => ⟨_, ⟨_, ⟨x.1, k.1⟩, rfl⟩, _, ⟨_, ⟨x.2, k.2⟩, rfl⟩, s⟩⟩

theorem inf (h : Rep m E) (h' : Rep n E') : Rep (m + n) fun a => E a ⊓ E' a := by
  obtain ⟨κ, μ, _, _, X, f, g, c, e⟩ := h
  obtain ⟨κ', μ', _, _, X', f', g', c', e'⟩ := h'
  refine ⟨κ ⊕ κ', (μ ⊕ μ') ⊕ ι, inferInstance, inferInstance, X.prod X',
    .pair (.pair (f.comp .fst) (f'.comp .snd)) (g'.comp .snd - g.comp .fst), g.comp .fst,
    by rw [Nat.card_sum]; push_cast; linarith, fun a => ?_⟩
  dsimp only
  rw [e, e', Lax.map_prod]
  ext x
  simp only [Lin.Sub.mem_map, mem_inf, Lin.Sub.mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app,
    Mat.pair_app, elim_eq_zero, sub_eq_zero]
  exact ⟨fun ⟨⟨y, h, i⟩, z, h', j⟩ => ⟨Sum.elim y z, ⟨⟨h.1, h'.1⟩, ⟨h.2, h'.2⟩, j.trans i.symm⟩, i⟩,
    fun ⟨z, ⟨x, k, d⟩, s⟩ => ⟨⟨_, ⟨x.1, k.1⟩, s⟩, _, ⟨x.2, k.2⟩, d.trans s⟩⟩

theorem eval {α : Type*} (f : α → L.Sub Unit) (p : Formula α) : Rep (leaves p) fun a => p.eval fun x => redAt v a (f x) := by
  induction p with
  | var x => simpa [leaves, Formula.eval] using red (v := v) (f x)
  | inf p q a b => exact a.inf b
  | sup p q a b => exact a.sup b

theorem stair (h : Rep n E) : Stair E := by
  obtain ⟨κ, μ, _, _, X, f, g, -, e⟩ := h
  obtain rfl := funext e
  exact (stair_ker X f).map g

theorem layers (r : RegularPlace v) (h : Rep n E) : ∃ k k' : ℝ → ℝ, AntitoneOn k (Ioi 0) ∧ AntitoneOn k' (Ioi 0) ∧
    (∀ a, k a ∈ Icc 0 n ∧ k' a ∈ Icc 0 n ∧ rk (E a) = k a - k' a) ∧
    ∀ a (h : IsLayer (a + a) 0 a), rk (E (a + a)) - rk (layerAt v h (E (a + a))) ≤ k a + k' a - (k (a + a) + k' (a + a)) := by
  obtain ⟨κ, μ, _, _, X, f, g, c, e⟩ := h
  have l (a) : rk (E a) = rk (redAt v a X ⊓ ker f) - rk (redAt v a X ⊓ ker (f.pair g)) := by
    have : redAt v a X ⊓ ker (f.pair g) = redAt v a X ⊓ ker f ⊓ ker g := by ext; simp [elim_eq_zero, and_assoc]
    rw [this, e]; linarith [rk_exact g (redAt v a X ⊓ ker f)]
  refine ⟨_, _, antitoneOn_ker r X f, antitoneOn_ker r X (f.pair g),
    fun a => ⟨⟨rk_nonneg _, (rk_le_card _).trans c⟩, ⟨rk_nonneg _, (rk_le_card _).trans c⟩, l a⟩, fun a h => ?_⟩
  have t := (stair_ker (v := v) X f).down h
  have d := dist_map_le g (layerAt v h (redAt v (a + a) X ⊓ ker f)) (redAt v a X ⊓ ker f)
  rw [dist_of_le t, dist_of_le (map_mono g t), ← lower_map, ← e, ← e] at d
  have u := rk_halves h ⟨h.pos.le, h.pos, le_rfl⟩ (redAt v (a + a) X ⊓ ker f)
  rw [layerAt_ker (s := a) _ rfl] at u
  linarith [l a, l (a + a)]

theorem exists_tendsto (r : RegularPlace v) (h : Rep n E) : ∃ x, Tendsto (fun a => rk (E a)) (𝓝[>] 0) (𝓝 x) := by
  obtain ⟨k, k', c, c', e, -⟩ := h.layers r
  simp only [fun a => (e a).2.2]
  exact ⟨_, (c.tendsto_nhdsGT ⟨n, by rintro _ ⟨a, -, rfl⟩; exact (e a).1.2⟩).sub
    (c'.tendsto_nhdsGT ⟨n, by rintro _ ⟨a, -, rfl⟩; exact (e a).2.1.2⟩)⟩

end Rep
end ShtukaTheory.Layer
