import Gln.GaussianModel.MaassForms.Factor.Defects
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Substitution.SectionsPreimages
noncomputable section
namespace Maass.Congruence
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Factor Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {E E' E'' A : Divisor G P} {δ δ' : ℝ} {T : Frame Ω G P} {R : Ω.Sub (ι ⊕ κ)}
  {f f' : Ω.Map ι κ} {g : Ω.Map κ μ}

theorem eventually_on_compl_sites (X : Ω.Sub ι) : ∀ᶠ T in late v.toGround, On T.sitesᶜ X := by
  obtain ⟨S, c, o⟩ := exists_on X
  exact (eventually_disjoint_sites c).mono fun T d => On.mono o d.subset_compl_left

theorem eventually_dom_of_field {X : Ω.Sub ι} (h : v.field X) : ∀ᶠ T in late v.toGround, v.dom T X := (eventually_on_compl_sites X).mono fun _ o => ⟨h, o⟩

theorem eventually_sections_linear_rule {X : Ω.Sub ι} {Y : Ω.Sub κ} (x : v.field X) (y : v.field Y) (m : Mat (ι ⊕ κ) μ) {ν : Type} [Finite ν] (c : Mat (ι ⊕ κ) ν) (Z : Ω.Sub μ)
    (h : ∀ a ∈ X, ∀ b ∈ Y, c.app (Sum.elim a b) = 0 → m.app (Sum.elim a b) ∈ Z) :
    ∀ᶠ T in late v.toGround, ∀ a ∈ v.Γ T X, ∀ b ∈ v.Γ T Y, c.app (Sum.elim a b) = 0 → m.app (Sum.elim a b) ∈ v.Γ T Z := by
  filter_upwards [eventually_mem_frames, eventually_dom_of_field x, eventually_dom_of_field y] with T t x y a p b q e
  have l : (X.prod Y ⊓ ker c).map m ≤ Z := by
    rintro _ ⟨u, ⟨⟨p, q⟩, e⟩, rfl⟩
    have := h (u ∘ .inl) (by simpa using! p) (u ∘ .inr) (by simpa using! q)
    rw [Sum.elim_comp_inl_inr] at this; exact this (by simpa using e)
  have s : Sum.elim a b ∈ v.Γ T (X.prod Y) := by rw [v.Γ_prod t x y]; simp [p, q]
  refine v.Γ_mono T l (v.map_Γ_le T m _ ⟨_, ?_, rfl⟩)
  rw [v.Γ_inf t (by in_class) (by in_class), v.Γ_const t (X := ker c) (by in_class) (by in_class)]
  exact ⟨s, by simpa using e, v.Γ_le _ _ s⟩

variable (v) in
def Moves (R : Ω.Sub (ι ⊕ κ)) (E E' : Divisor G P) (δ : ℝ) : Prop :=
  ∀ η > 0, ∀ᶠ T in late v.toGround, exc ((T.K E).pow ι) ((v.Γ T R).relSymm.relImage ((T.K E').pow κ)) ≤ T.unit * (δ + η)

namespace Moves

theorem mono (h : Moves v R E E' δ) (e : E'' ≤ E') (l : δ ≤ δ') : Moves v R E E'' δ' := fun η p =>
  (h η p).mono fun T k => (excess_mono₃ le_rfl (by gcongr)).trans (k.trans (by have := T.unit_pos; gcongr))

theorem shift (h : Moves v R E E' δ) (r : v.field R) (d : v.Div A) : Moves v R (A + E) (A + E') δ := fun η p => by
  filter_upwards [(tendsto_frame_sub d).eventually (h η p), eventually_mem_frames, eventually_dom_of_field r] with T k m r
  refine (excess_mono₃ le_rfl fun x => ?_).trans k
  simp only [mem_relImage, rel_relSymm, v.Γ_sub m r d]
  exact fun ⟨y, a, b⟩ => ⟨y, a, b.1⟩

protected theorem perm (h : Moves v R E E' δ) (g) : Moves v (perm g R) E E' δ := fun η p => by
  obtain ⟨w, S, c, h⟩ := eventually_wideFrames_iff.1 (h η p)
  refine eventually_wideFrames_iff.2 ⟨w, g '' S, c.image g, fun T m l d => ?_⟩
  have e : (T.move g⁻¹).move g = T := by ext : 2 <;> simp
  have k := h _ (v.move_mem m g⁻¹) l (by simpa using Set.disjoint_image_of_injective g⁻¹.injective d)
  rw [← (perm g).excess_hom_eq, Hom.map_relImage, Hom.map_relSymm, ← v.Γ_move, e] at k
  simpa using k

theorem const (c : v.const f.graph) (E) : Moves v f.graph E E 0 := fun η p => by
  filter_upwards [eventually_mem_frames, eventually_on_compl_sites f.graph] with T m o
  refine (excess_eq_zero₂.2 fun x h => ?_).trans_le (by have := T.unit_pos; positivity)
  have k := Anchored.pow_le_preimage (On.indep o (T.on_K E) disjoint_compl_left) h
  simp only [mem_relImage, rel_relSymm, v.Γ_const m c o]
  refine ⟨f x, by simpa using k, f.rel_graph.2 rfl, ?_⟩
  simp at h k ⊢
  exact ⟨fun i => T.K_le E (h i), fun i => T.K_le E (k i)⟩

theorem comp (k : Moves v g.graph E' E'' δ') (h : Moves v f.graph E E' δ) (b : v.field g.graph) (a : v.field f.graph) :
    Moves v (g.comp f).graph E E'' (δ' + δ) := fun η p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p), eventually_sections_linear_rule a b (.prod .fst .snd) (Mat.snd.comp .fst - Mat.fst.comp .snd) (g.comp f).graph
    (by simp +contextual [Lin.Map.mem_graph, sub_eq_zero])] with T h k r
  have e := exc_relImage_le₂ (v.Γ T f.graph).relSymm (v.Γ T f.graph).relSymm ((T.K E').pow κ) ((v.Γ T g.graph).relSymm.relImage ((T.K E'').pow μ))
  rw [excess_self₃, zero_add] at e
  refine (excess_mono₃ le_rfl fun x => ?_).trans ((excess_triangle₄ ..).trans ((add_le_add h (e.trans k)).trans (by linarith)))
  simp only [mem_relImage, rel_relSymm]
  exact fun ⟨y, ⟨z, m, q⟩, p⟩ => ⟨z, m, by simpa using! r _ p _ q (by simp)⟩

theorem add (h : Moves v f.graph E E' δ) (k : Moves v f'.graph E E' δ') (a : v.field f.graph) (b : v.field f'.graph) :
    Moves v (f + f').graph E E' (δ + δ') := fun η p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p), eventually_sections_linear_rule a b (.pair (Mat.fst.comp .fst) (Mat.snd.comp .fst + Mat.snd.comp .snd))
    (Mat.fst.comp .snd - Mat.fst.comp .fst) (f + f').graph (by simp [Lin.Map.mem_graph, sub_eq_zero]; intro a p b q e; rw [p, ← e, q]; rfl)] with T h k r
  refine (excess_mono₃ le_rfl fun x => ?_).trans ((excess_inf_le₂ ..).trans ((add_le_add h k).trans (by linarith)))
  simp only [mem_inf, mem_relImage, rel_relSymm]
  exact fun ⟨⟨y, m, p⟩, z, n, q⟩ => ⟨y + z, add_mem m n, by simpa using! r _ p _ q (by simp)⟩

theorem iff_rk (a : v.field f.graph) : Moves v f.graph E E' δ ↔ ∀ η > 0, ∀ᶠ T in late v.toGround,
    T.unit * (Nat.card ι * (T.width - E.mass) - δ - η) ≤ rk (v.Γ T f.graph ⊓ ((T.K E).pow ι).prod ((T.K E').pow κ)) := by
  refine forall₂_congr fun η _ => eventually_congr ?_
  filter_upwards [eventually_mem_frames, eventually_dom_of_field a, tendsto_frameWidth_atTop.eventually_ge_atTop E.mass] with T m a w
  have z := v.Γ_comap m a .inr
  rw [f.graph_functional, v.Γ_const m (by in_class) (by in_class), bot_inf_eq] at z
  have : (v.Γ T f.graph ⊓ ((T.K E).pow ι).prod ((T.K E').pow κ)).comap .inr = ⊥ :=
    le_bot_iff.1 <| z ▸ fun y h => ⟨h.1, pow_mono (T.K_le E') (by simpa using h.2.2)⟩
  have e : (v.Γ T f.graph ⊓ ((T.K E).pow ι).prod ((T.K E').pow κ)).map .fst = (T.K E).pow ι ⊓ (v.Γ T f.graph).relSymm.relImage ((T.K E').pow κ) := by
    ext x; rw [mem_map_fst]; simp only [mem_inf, mem_relImage, rel_relSymm]; simp [Lin.Sub.Rel]; tauto
  rw [← rk_map_fst_add, this, e, excess_eq_rank_sub_rank_inf₂, rk_pow, T.rk_K_of_le w, rk_bot]
  constructor <;> intro <;> linarith

theorem inv {f g : Ω.Map Unit Unit} (h : Moves v f.graph E E' δ) (a : v.field f.graph) (e : g.graph = f.graph.relSymm) :
    Moves v g.graph E' E (δ + (E.mass - E'.mass)) := by
  refine (iff_rk (e ▸ v.field.relSymm a)).2 fun η p => ((iff_rk a).1 h η p).mono fun T h => ?_
  rw [← rk_relSymm] at h
  refine le_trans (by simp only [Nat.card_unique, Nat.cast_one]; linarith) (h.trans (rk_mono fun x ⟨s, p, q⟩ => ⟨?_, by simpa using q, by simpa using p⟩))
  refine v.Γ_mono T (B := g.graph) ?_ (v.map_Γ_le T (.pull .swap) _ ⟨_, s, by ext (_ | _) <;> simp⟩)
  rw [e, map_le_iff]; intro x m; simpa [relSymm, Lin.Map.mem_graph] using m

theorem ht_ker {f : Ω.Map ι Unit} (h : Moves v f.graph E E' δ) (a : v.field f.graph) (s : Surjective f) :
    v.Subbundle₃ f.ker ∧ v.ht f.ker ≤ E.mass - E'.mass + δ := by
  have b : v.field f.ker := Class.HasMap.preimage a (by in_class)
  suffices ∀ η > 0, v.Subbundle₃ f.ker ∧ v.ht f.ker ≤ E.mass - E'.mass + δ + η from ⟨(this 1 one_pos).1, le_of_forall_pos_le_add fun η p => (this η p).2⟩
  refine fun η p => v.ht_le b (((tendsto_frameWidth_atTop (F := v.toGround)).atTop_add (tendsto_const_nhds (x := -E.mass))).frequently (Eventually.frequently ?_))
  filter_upwards [(iff_rk a).1 h η p, eventually_mem_frames, eventually_dom_of_field a, eventually_dom_of_field b, tendsto_frameWidth_atTop.eventually_ge_atTop E'.mass] with T h m a b w
  have r := f.rk_ker_add_range
  rw [f.surjective_iff.1 s, rk_top, Nat.card_unique, Nat.cast_one] at r
  have k : (v.Γ T f.graph ⊓ ((T.K E).pow ι).prod (T.K E')).comap .inl ≤ v.Γ T f.ker ⊓ (T.K E).pow ι := fun x h => by
    have : x ∈ (T.K E).pow ι := by simpa using h.2.1
    rw [show f.ker = f.graph.comap .inl by ext; simp [Lin.Map.mem_graph]; rfl, v.Γ_comap m a]
    exact ⟨⟨h.1, pow_mono (T.K_le E) this⟩, this⟩
  have i : (v.Γ T f.graph ⊓ ((T.K E).pow ι).prod (T.K E')).map .snd ≤ T.K E' := map_le_iff.2 (inf_le_right.trans inf_le_right)
  replace k := rk_mono k; replace i := rk_mono i
  rw [pow_unit, ← rk_map_snd_add, ← r] at h
  rw [v.rk_Γ_inf m b] at k; rw [T.rk_K_of_le w] at i
  exact le_of_mul_le_mul_left (by rw [← sub_eq_add_neg]; linarith) T.unit_pos

end Moves

abbrev Signed (P : Type) := (P → ℝ) × ℝ

def signed : Divisor G P →+ Signed P := ⟨⟨fun E => (E, E.mass), by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩

@[simp] theorem signed_snd : (signed E).2 = E.mass := rfl

variable (v) in
structure Pole (f : Ω.Map ι κ) (D : Signed P) (δ : ℝ) : Prop where
  field : v.field.HasMap f
  out : ∃ E E', v.Div E ∧ v.Div E' ∧ signed E - signed E' = D ∧ Moves v f.graph E E' δ

namespace Pole
variable {D D' : Signed P}

theorem const (c : v.const f.graph) : Pole v f 0 0 := ⟨v.const_le c, 0, 0, v.div_zero, v.div_zero, sub_self _, .const c 0⟩

theorem mono (h : Pole v f D δ) (d : v.Div A) (e : D + signed A = D') (l : δ ≤ δ') : Pole v f D' δ' := by
  obtain ⟨a, E, E', p, q, rfl, h⟩ := h
  exact ⟨a, _, _, d.add p, q, by rw [← e, map_add]; abel, (h.shift a d).mono le_add_self l⟩

theorem of_le (h : Pole v f D δ) (l : δ ≤ δ') (e : D = D' := by simp) : Pole v f D' δ' := h.mono v.div_zero (by simpa) l

protected theorem perm (h : Pole v f D δ) (g) (e : f'.graph = perm g f.graph) : Pole v f' D δ :=
  let ⟨a, E, E', p, q, r, h⟩ := h
  ⟨show v.field _ from e ▸ v.field.perm_mem g a, E, E', p, q, r, e ▸ h.perm g⟩

theorem comp (k : Pole v g D δ) (h : Pole v f D' δ') : Pole v (g.comp f) (D + D') (δ + δ') := by
  obtain ⟨a, E, E', p, q, rfl, h⟩ := h
  obtain ⟨b, A, A', r, s, rfl, k⟩ := k
  exact ⟨b.comp a, _, _, r.add p, q.add s, by simp only [map_add]; abel, (k.shift b q).comp (add_comm A E' ▸ h.shift a r) b a⟩

theorem add (h : Pole v f D δ) (k : Pole v f' D δ') : Pole v (f + f') D (δ + δ') := by
  obtain ⟨a, E, E', p, q, rfl, h⟩ := h
  obtain ⟨b, A, A', r, s, e, k⟩ := k
  rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add] at e
  replace e : A + E' = E + A' := DFunLike.coe_injective (congrArg Prod.fst e)
  exact ⟨a.add b, _, _, r.add p, r.add q, by simp, (h.shift a r).add (by rw [e, add_comm A]; exact k.shift b p) a b⟩

theorem sum {α : Type*} {s : Finset α} {f : α → Ω.Map ι κ} (n : s.Nonempty) (h : ∀ a, Pole v (f a) D δ) : Pole v (∑ a ∈ s, f a) D (s.card * δ) := by
  induction n using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a
  | cons a s _ _ ih => rw [Finset.sum_cons, Finset.card_cons]; exact ((h a).add ih).of_le (by push_cast; linarith)

theorem inv {f g : Ω.Map Unit Unit} (h : Pole v f D δ) (e : g.graph = f.graph.relSymm) : Pole v g (-D) (δ + D.2) := by
  obtain ⟨a, E, E', p, q, rfl, h⟩ := h
  exact ⟨show v.field _ from e ▸ v.field.relSymm a, _, _, q, p, by simp, h.inv a e⟩

theorem ht_ker {f : Ω.Map ι Unit} (h : Pole v f D δ) (s : Surjective f) : v.Subbundle₃ f.ker ∧ v.ht f.ker ≤ D.2 + δ := by
  obtain ⟨a, E, E', -, -, rfl, h⟩ := h
  exact h.ht_ker a s

theorem finiteHeight_graph_of_pole {f : Ω.Map ι Unit} (h : Pole v f D δ) : v.Subbundle₃ f.graph := by
  obtain ⟨E, E', p, q, rfl, -⟩ := h.out
  have a := (h.comp (const (Class.HasMap.ofMat (.fst : Mat (ι ⊕ Unit) ι)))).mono q (D' := signed E) (by simp) le_rfl
  convert ((a.add ((const (Class.HasMap.ofMat (-.snd))).mono p (by simp) le_rfl)).ht_ker fun y => ⟨Sum.elim 0 (-y), by ext; simp⟩).1
  ext; simp [Lin.Map.mem_graph, add_neg_eq_zero]

end Pole
end Maass.Congruence
