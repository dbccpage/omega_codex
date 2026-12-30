import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.BoundedDepth

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub

variable {L : Lin} [Tensor L] [Complete L] [Products L] {R : Subring (Op L)} {a b : Op L} {δ ε : ℝ} {U : Set Site}

def Beside (R : Set (Op L)) (ε : ℝ) (a : Op L) : Prop := ∃ b ∈ R, ‖a - b‖ ≤ ε

def IsFrac (R : Set (Op L)) (ε : ℝ) (a : Op L) : Prop := ∀ U : Set Site, U.Countable → ∃ σ, Lies Uᶜ σ ∧ 1 - ε ≤ ‖σ‖ ∧ Beside R ε σ ∧ Beside R ε (a * σ)

theorem Beside.mono {R : Set (Op L)} (h : Beside R δ a) (l : δ ≤ ε) : Beside R ε a := h.imp fun _ => .imp_right l.trans'

theorem Beside.mul : Beside R δ a → Beside R ε b → Beside R (δ + ε) (a * b) | ⟨x, m, p⟩, ⟨y, n, q⟩ => ⟨_, mul_mem m n, by
  grw [norm_sub_le_norm_sub_add_norm_sub _ (x * b), ← sub_mul, ← mul_sub, rank_mul_le_left (a - x), rank_mul_le_right, p, q]⟩

theorem exists_common (x : ∀ ε > 0, IsFrac R ε a) (y : ∀ ε > 0, IsFrac R ε b) (p : 0 < ε) (c : U.Countable) :
    ∃ σ, Lies Uᶜ σ ∧ 1 - ε ≤ ‖σ‖ ∧ Beside R ε σ ∧ Beside R ε (a * σ) ∧ Beside R ε (b * σ) ∧ Beside R ε (a * b * σ) := by
  obtain ⟨S, s, l⟩ := exists_lies b
  obtain ⟨σ, o, big, u, v⟩ := x _ (half_pos p) _ (c.union s)
  obtain ⟨τ, o', big', u', v'⟩ := y _ (half_pos p) _ c
  have e : Commute b σ := Apart.commute ⟨S, l, o.mono (by grind)⟩
  rw [← add_halves ε]
  exact ⟨σ * τ, (lying (Op L) Uᶜ).mul_mem (o.mono (by grind)) o', by linarith [rank_sylvester σ τ], u.mul u', mul_assoc a .. ▸ v.mul u',
    e.left_comm τ ▸ u.mul v', e.mul_mul_mul_comm .. ▸ v.mul v'⟩

theorem isFrac_of_mem (m : a ∈ R) (ε) (p : 0 < ε) : IsFrac R ε a := fun _ _ =>
  ⟨1, .of_fixed smul_one, by simp [p.le], ⟨1, one_mem R, by simp [p.le]⟩, a, m, by simp [p.le]⟩

def fractions (R : Subring (Op L)) : Subring (Op L) where
  carrier := {a | ∀ ε > 0, IsFrac (R : Set (Op L)) ε a}
  one_mem' := isFrac_of_mem (one_mem R)
  zero_mem' := isFrac_of_mem (zero_mem R)
  mul_mem' x y _ p _ c := let ⟨σ, o, big, u, _, _, v⟩ := exists_common x y p c; ⟨σ, o, big, u, v⟩
  add_mem' x y ε p _ c :=
    let ⟨σ, o, big, u, ⟨_, m, v⟩, ⟨_, n, w⟩, _⟩ := exists_common x y (half_pos p) c
    ⟨σ, o, by linarith, u.mono (by linarith), _, add_mem m n, by grw [add_mul, add_sub_add_comm, norm_add_le, v, w, add_halves]⟩
  neg_mem' x ε p U c := let ⟨σ, o, big, u, _, m, v⟩ := x ε p U c; ⟨σ, o, big, u, _, neg_mem m, by rwa [neg_mul, neg_sub_neg, norm_sub_rev]⟩

theorem mem_fractions (h : ∀ ε > 0, IsFrac (fractions R) ε a) : a ∈ fractions R := fun ε p U c => by
  obtain ⟨σ, o, big, ⟨s, m, u⟩, b, n, v⟩ := h _ (half_pos p) U c
  obtain ⟨τ, o', big', -, u', v', -⟩ := exists_common m n (half_pos p) c
  have move {x y : Op L} (l : ‖x - y‖ ≤ ε / 2) (h : Beside (R : Set (Op L)) (ε / 2) (y * τ)) : Beside (R : Set (Op L)) ε (x * τ) :=
    h.imp fun _ => .imp_right fun k => by grw [norm_sub_le_norm_sub_add_norm_sub _ (y * τ), ← sub_mul, rank_mul_le_left, l, k, add_halves]
  exact ⟨σ * τ, (lying (Op L) Uᶜ).mul_mem o o', by linarith [rank_sylvester σ τ], move u u', mul_assoc a .. ▸ move v v'⟩

theorem exists_numerator (m : a ∈ fractions R) (X : L.Sub Unit) (p : 0 < ε) :
    ∃ b ∈ R, ∀ Y, dist (img a X) (img b Y) ≤ 3 * ε + dist X Y ∧ dist (pre a X) (pre b Y) ≤ 3 * ε + dist X Y := by
  obtain ⟨S, c, oa, oi, op⟩ := Site.exists_large ((eventually_on a.graph).and ((eventually_on (img a X)).and (eventually_on (pre a X))))
  obtain ⟨σ, l, big, -, b, m, near⟩ := m ε p S c
  have small Z : rk (Z ⊓ σ.ker) ≤ ε := (rk_mono inf_le_right).trans (by rw [Op.rk_ker]; linarith)
  have u : dist (img a X) (img (a * σ) X) ≤ ε := by
    rw [(Apart.commute ⟨S, Op.lies_iff.2 oa, l⟩).eq, img_mul, dist_comm, dist_eq_two_mul_excess, excess_eq_zero₂.2 (keeps_of_lies oi l), rk_img (a := σ), excess_eq_rank_sub_rank_inf₂]
    linarith [small (img a X)]
  have v : dist (pre a X) (pre (a * σ) X) ≤ ε := by
    rw [show pre (a * σ) X = pre σ (pre a X) by ext; simp, dist_eq_two_mul_excess, excess_eq_zero₂.2 (img_le_iff.1 (keeps_of_lies op l))]
    have := rk_mono (img_le_iff.2 (le_refl (pre σ (pre a X))))
    rw [rk_img, excess_eq_rank_sub_rank_inf₂] at this
    linarith [small (pre σ (pre a X))]
  refine ⟨b, m, fun Y => ⟨?_, ?_⟩⟩
  · grw [dist_triangle _ (img (a * σ) X), u, img, img, dist_map_le, dist_inf_inf, dist_comap_le, Op.dist_graph]; linarith
  · grw [dist_triangle _ (pre (a * σ) X), v, pre, pre, dist_map_le, dist_inf_inf, dist_comap_le, Op.dist_graph]; linarith

theorem built_of_fractions {c X} (h : Built (fractions R) c X) (p : 0 < ε) : ∃ Y : L.Sub Unit, Built R c Y ∧ dist X Y ≤ ε := by
  obtain ⟨a, m, rfl⟩ := h
  induction c generalizing a ε with
  | zero => exact ⟨⊤, .top (zero_mem R) (one_mem R), by simp [formula, p.le]⟩
  | succ c ih =>
    have q : 0 < ε / 12 := by positivity
    choose Y y near using fun l => ih q (fun w => a (l :: w)) fun _ => m _
    obtain ⟨b₀, m₀, h₀⟩ := exists_numerator (m [] 0) (formula c fun w => a (0 :: w)) q
    obtain ⟨b₁, m₁, h₁⟩ := exists_numerator (m [] 1) (formula c (fun w => a (1 :: w)) ⊓ pre (a [] 2) (formula c fun w => a (2 :: w))) q
    obtain ⟨b₂, m₂, h₂⟩ := exists_numerator (m [] 2) (formula c fun w => a (2 :: w)) q
    refine ⟨_, .step m₀ m₁ m₂ (y 0) (y 1) (y 2), ?_⟩
    grw [formula, dist_sup_sup, (h₀ _).1, (h₁ _).1, dist_inf_inf, (h₂ _).2]
    linarith [near 0, near 1, near 2]

end FormsAsCovers.Summit.Closed
