import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.Preheight

noncomputable section
namespace SteinbergRankThree.Descent.Heights.Preheight
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {L : Lin} [Tensor L] {k : SubField L} (P : Preheight k) {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {B : L.Sub Unit} {a b m u v : ℝ}

def HeightLe₃ (Y : L.Sub ι) (a : ℝ) : Prop := (Y, a) ∈ closure {p : L.Sub ι × ℝ | P.fin p.1 ∧ P.t p.1 ≤ p.2}

def height (Y : L.Sub ι) : ℝ := sInf {a | P.HeightLe₃ Y a}

variable {P}

theorem HeightLe₃.of_tendsto {l : Filter ℕ} [l.NeBot] {X : ℕ → L.Sub ι} {f} (x : Tendsto X l (𝓝 Y)) (t : Tendsto f l (𝓝 a))
    (h : ∀ n, P.fin (X n) ∧ P.t (X n) ≤ f n) : P.HeightLe₃ Y a := mem_closure_of_tendsto (x.prodMk_nhds t) (.of_forall h)

theorem HeightLe₃.exists_seq (h : P.HeightLe₃ Y a) : ∃ (X : ℕ → L.Sub ι) (f : _), Tendsto X atTop (𝓝 Y) ∧ Tendsto f atTop (𝓝 a) ∧ ∀ n, P.fin (X n) ∧ P.t (X n) ≤ f n :=
  let ⟨_, m, t⟩ := mem_closure_iff_seq_limit.1 h; ⟨_, _, t.fst_nhds, t.snd_nhds, m⟩

theorem HeightLe₃.of_fin (y : P.fin Y) : P.HeightLe₃ Y (P.t Y) := subset_closure ⟨y, le_rfl⟩
theorem HeightLe₃.const (y : k Y) : P.HeightLe₃ Y 0 := P.t_const y ▸ .of_fin (P.fin_const y)
theorem HeightLe₃.nonneg (h : P.HeightLe₃ Y a) : 0 ≤ a := let ⟨_, _, _, t, m⟩ := h.exists_seq; ge_of_tendsto' t fun n => (P.t_nonneg _).trans (m n).2

theorem HeightLe₃.mono (h : P.HeightLe₃ Y a) (l : a ≤ b) : P.HeightLe₃ Y b :=
  let ⟨_, _, x, t, m⟩ := h.exists_seq; max_eq_right l ▸ .of_tendsto x (t.max tendsto_const_nhds) fun n => (m n).imp_right le_max_of_le_left

theorem HeightLe₃.height_le (h : P.HeightLe₃ Y a) : P.height Y ≤ a := csInf_le ⟨0, fun _ => HeightLe₃.nonneg⟩ h
theorem HeightLe₃.height (h : P.HeightLe₃ Y a) : P.HeightLe₃ Y (P.height Y) :=
  (isClosed_closure.preimage (f := fun a : ℝ => (Y, a)) (by fun_prop)).csInf_mem ⟨a, h⟩ ⟨0, fun _ => HeightLe₃.nonneg⟩

variable [Complete L]

theorem HeightLe₃.submod (h : P.HeightLe₃ X a) (h' : P.HeightLe₃ Y b) : ∃ c, P.HeightLe₃ (X ⊓ Y) c ∧ P.HeightLe₃ (X ⊔ Y) (a + b - c) := by
  obtain ⟨U, f, u, s, x⟩ := h.exists_seq
  obtain ⟨V, g, v, t, y⟩ := h'.exists_seq
  obtain ⟨M, le⟩ := (s.add t).bddAbove_range
  have key n := (t_submod (x n).1 (y n).1).trans (add_le_add (x n).2 (y n).2)
  obtain ⟨c, -, φ, m, lim⟩ := (isCompact_Icc (a := 0) (b := M)).tendsto_subseq (x := fun n => P.t (U n ⊓ V n)) fun n =>
    ⟨P.t_nonneg _, by linarith [le ⟨n, rfl⟩, key n, P.t_nonneg (U n ⊔ V n)]⟩
  have m := m.tendsto_atTop
  exact ⟨c, .of_tendsto ((u.inf_nhds v).comp m) lim fun n => ⟨Class.inf _ (x _).1 (y _).1, le_rfl⟩,
    .of_tendsto ((u.sup_nhds v).comp m) (((s.add t).comp m).sub lim) fun n => ⟨Class.sup _ (x _).1 (y _).1, le_sub_iff_add_le.2 (key _)⟩⟩

theorem HeightLe₃.relImage {R : L.Sub (ι ⊕ κ)} (h : P.HeightLe₃ Y a) (r : k R) : P.HeightLe₃ (R.relImage Y) a :=
  let ⟨_, _, x, t, m⟩ := h.exists_seq
  .of_tendsto ((Continuous.tendsto (f := R.relImage) (by fun_prop) _).comp x) t fun n =>
    ⟨Class.relImage _ (P.fin_const r) (m n).1, (t_relImage r (m n).1).trans (m n).2⟩

theorem HeightLe₃.map (h : P.HeightLe₃ Y a) (f : Mat ι κ) : P.HeightLe₃ (Y.map f) a := by simpa using h.relImage (Class.relOfMat (f := f) _)
theorem HeightLe₃.comap (h : P.HeightLe₃ Y a) (f : Mat κ ι) : P.HeightLe₃ (Y.comap f) a := by simpa using h.relImage (Class.relSymm _ (Class.relOfMat (f := f) _))
theorem HeightLe₃.inf (h : P.HeightLe₃ X a) (h' : P.HeightLe₃ Y b) : P.HeightLe₃ (X ⊓ Y) (a + b) := let ⟨_, x, y⟩ := h.submod h'; x.mono (sub_nonneg.1 y.nonneg)

theorem HeightLe₃.exact (h : P.HeightLe₃ Y a) (f : Mat ι κ) : ∃ c, P.HeightLe₃ (Y ⊓ ker f) c ∧ P.HeightLe₃ (Y.map f) (a - c) :=
  (h.submod (.const (Y := ker f) (by in_class))).imp fun c h => ⟨h.1, by
    have := h.2.map f; rwa [← Lin.Sub.comap_map, (gc f).l_u_l_eq_l, add_zero] at this⟩

variable (P) in
@[reducible] def degrees : Degrees L where
  divisors := ⟨Empty, ⊤, fun _ _ => trivial, 0, fun _ _ => le_rfl⟩
  Bdl :=
    { Mem Y := ∃ a, P.HeightLe₃ Y a
      top := ⟨0, .const k.top⟩
      inf := fun ⟨_, x⟩ ⟨_, y⟩ => ⟨_, x.inf y⟩
      map := fun ⟨_, x⟩ => ⟨_, x.map _⟩
      comap := fun ⟨_, x⟩ => ⟨_, x.comap _⟩ }
  ht := P.height
  vol _ _ := 0
  dense := (P.dense _).mono fun _ x => ⟨_, .of_fin x⟩
  closed {ι} _ a := by
    convert isClosed_closure.preimage (f := fun Y : L.Sub ι => (Y, a)) (t := closure {p | P.fin p.1 ∧ P.t p.1 ≤ p.2}) (by fun_prop)
    exact Set.ext fun Y => ⟨fun ⟨⟨_, h⟩, l⟩ => h.height.mono l, fun h => ⟨⟨a, h⟩, HeightLe₃.height_le h⟩⟩
  ht_nonneg := fun ⟨_, x⟩ => x.height.nonneg
  ht_top := (HeightLe₃.const k.top).height_le.antisymm (HeightLe₃.const k.top).height.nonneg
  ht_prod {ι κ _ _ X Y} := fun ⟨_, x⟩ ⟨_, y⟩ => by
    have p : P.HeightLe₃ (X.prod Y) _ := (x.height.comap _).inf (y.height.comap _)
    obtain ⟨c, h, h'⟩ := p.height.exact .snd
    replace h := h.comap .inl
    rw [show (X.prod Y ⊓ ker .snd).comap .inl = X by ext; simp [Pi.zero_def]] at h
    rw [show (X.prod Y).map .snd = Y by simp] at h'
    linarith [p.height_le, h.height_le, h'.height_le]
  continuous_vol _ := continuous_const
  vol_zero _ := rfl
  vol_bot _ := rfl
  vol_add := by simp
  vol_prod := by simp
  vol_diagonal _ _ := rfl
  exact {_ _ _ _ f _ _ _} _ := fun ⟨_, x⟩ => by
    obtain ⟨c, h, h'⟩ := x.height.exact f
    linarith [h.height_le, h'.height_le]

variable (P) in
def Computes [Degrees L] : Prop := ∀ {ι : Type} [Finite ι] {Y : L.Sub ι} {a}, Bdl Y ∧ ht Y ≤ a ↔ P.HeightLe₃ Y a

theorem computes : letI := P.degrees; P.Computes := ⟨fun ⟨⟨_, h⟩, l⟩ => h.height.mono l, fun h => ⟨⟨_, h⟩, h.height_le⟩⟩

namespace Computes
variable [Degrees L] (H : P.Computes)
include H

omit [Complete L] in
theorem neutral (y : k Y) : Neutral Y := neutral_iff_le.2 (H.2 (.const y))

omit [Complete L] in
theorem bundle_of_finite (y : P.fin Y) : Bdl Y := (H.2 (.of_fin y)).1

theorem exists_seq (y : Bdl Y) {W : ℕ → L.Sub κ} (i : ∀ n, Indep Y (W n)) : ∃ (X : ℕ → L.Sub ι) (f : _), Tendsto X atTop (𝓝 Y) ∧
    Tendsto f atTop (𝓝 (ht Y)) ∧ ∀ n, P.fin (X n) ∧ P.t (X n) ≤ f n ∧ Indep (X n) (W n) := by
  obtain ⟨X, f, x, t, h⟩ := (H.1 ⟨y, le_rfl⟩).exists_seq
  choose g e j using fun n => RankTwoForms.Slopes.exists_away (i n) (X n)
  refine ⟨fun n => perm (g n) (X n), f, ?_, t, fun n => ⟨P.fin_perm _ (h n).1, (t_perm (h n).1 _).trans_le (h n).2, j n⟩⟩
  rw [tendsto_iff_dist_tendsto_zero] at x ⊢
  exact x.congr fun n => by rw [← (perm (g n)).dist_eq, e]

theorem ht_eq (y : P.fin B) : ht B = P.c B := by
  obtain ⟨X, f, x, t, h⟩ := (H.1 ⟨H.bundle_of_finite y, le_rfl⟩).exists_seq
  refine ((H.2 (.of_fin y)).2.trans_eq (t_unit y)).antisymm <| le_of_forall_pos_le_add fun ε e => ge_of_tendsto (t.add_const ε) ?_
  filter_upwards [x.eventually (P.lower y e)] with n l
  linarith [l (h n).1, (h n).2, t_unit (h n).1]

theorem le_add {g : L.Sub Unit → ℝ} (c : Continuous g) (l : ∀ X, P.fin X → m ≤ P.c X + g X) (y : Bdl B) : m ≤ ht B + g B := by
  obtain ⟨X, f, x, t, h⟩ := (H.1 ⟨y, le_rfl⟩).exists_seq
  refine ge_of_tendsto' (t.add ((c.tendsto _).comp x)) fun n => ?_
  dsimp; linarith [l _ (h n).1, (h n).2, t_unit (h n).1]

theorem copy (g) (Y : L.Sub ι) (y : Bdl Y) : Bdl (perm g Y) ∧ ht (perm g Y) = ht Y := by
  have h (g) {Y : L.Sub ι} (y : Bdl Y) : Bdl (perm g Y) ∧ ht (perm g Y) ≤ ht Y :=
    let ⟨X, f, x, t, h⟩ := (H.1 ⟨y, le_rfl⟩).exists_seq
    H.2 <| .of_tendsto (((perm g).continuous.tendsto _).comp x) t fun n => ⟨P.fin_perm _ (h n).1, (t_perm (h n).1 _).trans_le (h n).2⟩
  exact ⟨(h g y).1, (h g y).2.antisymm (by simpa using (h g⁻¹ (h g y).1).2)⟩

theorem ht_sup_le (x : Bdl X) (y : Bdl B) (i : Indep X B) : ht (X ⊔ B.pow ι) ≤ (1 - rk B) * ht X + (Nat.card ι - rk X) * ht B := by
  obtain ⟨U, f, u, s, p⟩ := H.exists_seq x fun _ => i
  obtain ⟨V, g, v, t, q⟩ := H.exists_seq y fun n => (p n).2.2.symm
  refine (H.2 <| .of_tendsto (u.sup_nhds ((Continuous.tendsto (f := pow ι) (by fun_prop) _).comp v))
    (((((continuous_rk.tendsto _).comp v).const_sub 1).mul s).add ((((continuous_rk.tendsto _).comp u).const_sub _).mul t)) fun n =>
      ⟨Class.sup _ (p n).1 (Class.pow _ (q n).1), (t_sup_pow (p n).1 (q n).1 (q n).2.2.symm).trans_le ?_⟩).2
  dsimp; gcongr
  exacts [by simpa using rk_mono (le_top (a := V n)), (p n).2.1, by simpa using rk_mono (le_top (a := U n)), (q n).2.1]

theorem ht_inf_le (x : Bdl X) (c : k B) (i : Indep X B) : ht (X ⊓ B.pow ι) ≤ rk B * ht X := by
  obtain ⟨U, f, u, s, p⟩ := H.exists_seq x fun _ => i
  exact (H.2 <| .of_tendsto (u.inf_nhds tendsto_const_nhds) (s.const_mul _) fun n => ⟨Class.inf _ (p n).1 (Class.pow _ (P.fin_const c)),
    (t_inf_pow (p n).1 c (p n).2.2).trans_le (mul_le_mul_of_nonneg_left (p n).2.1 (rk_nonneg _))⟩).2

theorem ht_pack_le {Φ} (x : Bdl X) (q : IsPacking Φ) (c : k Φ) (i : Indep X Φ) : Bdl (pack Φ X) ∧ ht (pack Φ X) ≤ ht X / Nat.card ι := by
  obtain ⟨U, f, u, s, p⟩ := H.exists_seq x fun _ => i
  have := q.nonempty
  refine H.2 <| .of_tendsto ((continuous_pack.tendsto _).comp u) (s.div_const _) fun n => ?_
  have b := Class.pack _ (P.fin_const c) (p n).1
  exact ⟨b, (t_unit b).trans_le <| (le_div_iff₀' (mod_cast Nat.card_pos)).2 ((t_eq (p n).1 q c (p n).2.2).ge.trans (p n).2.1)⟩

theorem le_pack [RankTwoForms.Slopes.Plenty k] {Φ} (h : ∀ X, Bdl X → m ≤ ht X + u * exc X Y + v * exc Y X) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (p : IsPacking Φ) (c : k Φ)
    (i : Indep Y Φ) (B : L.Sub Unit) (y : P.fin B) : m / Nat.card ι ≤ P.c B + u * exc B (pack Φ Y) + v * exc (pack Φ Y) B := by
  obtain ⟨E, e, j, d, -⟩ := RankTwoForms.Slopes.exists_compl k i.base.symm
  have x : P.HeightLe₃ (unpack Φ B) (P.c B) := by
    convert (HeightLe₃.of_fin y).relImage (Class.relSymm _ c)
    · ext; simp [mem_unpack, mem_relImage, Lin.Sub.Rel]
    exact (t_unit y).symm
  replace x := H.2 x
  have key := spectator_le h x.1 u0 v0 d i.base j.symm H.copy fun Z z d =>
    have b : Bdl (Z ⊓ E.pow ι) := Class.inf _ z (Class.pow _ (H.neutral e).1)
    ⟨Class.sup _ x.1 b, by linarith [ht_sup_add_inf x.1 b, ht_nonneg (Class.inf _ x.1 b), H.ht_inf_le z e d]⟩
  have l : exc (unpack Φ B) Y ≤ exc (unpack Φ B) (Y ⊓ (packBase Φ).pow ι) := by gcongr; exact inf_le_left
  rw [← p.packs.unpack_pack, p.packs.exc_unpack_unpack] at key l
  rw [p.rk_base] at key
  linear_combination key + x.2 + u * l

end Computes
end SteinbergRankThree.Descent.Heights.Preheight
