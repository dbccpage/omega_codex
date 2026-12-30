import Gln.GaussianModel.Foundations.Motives.Recurrence.Frames

noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Galois Lin.Sub Filter Topology
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {K : SubField L} {S W : Set Site} {A G B X Y : L.Sub Unit} {τ m δ η π c : ℝ}

variable (K) in
def Interpolates (A : L.Sub Unit) (η π : ℝ) : Prop := ∀ ⦃X E : L.Sub Unit⦄ ⦃c τ m : ℝ⦄, 0 ≤ τ → Bound K X τ m →
  (∀ (Ω : Lin) [Tensor Ω] (x : Point L Ω) (y : SitedFieldEmbedding L Ω), (∀ D : L.Sub Unit, K D → x D = y D) → dist (x A) (y A) ≤ η → c ≤ rk (x X ⊓ y E)) →
    π * c ≤ τ * rk E + m

theorem exists_frame [Complete L] (rich : K.Rich) (cW : W.Countable) (a : On W A) (pos : 0 < rk A)
    (h : ∀ η > 0, ∃ π > 0, Interpolates K A η π) (d : 0 < δ) (d' : δ ≤ 1 / 4) : ∃ G B, Frame K W A (10 * δ) G B := by
  by_contra no
  obtain ⟨θ, p, p', slow⟩ : ∃ θ > 0, θ < 1 ∧ 1 - δ / 2 ≤ θ ^ 4 :=
    ⟨1 + -δ / 8, by linarith, by linarith, (one_add_mul_le_pow (by linarith) 4).trans' (by push_cast; linarith)⟩
  obtain ⟨ρ, l, l'⟩ := exists_between p'
  have := p.trans l
  obtain ⟨π, p0, h⟩ := h (2 * (1 - ρ) * rk A) (by nlinarith)
  have all (r : ℕ) : ∃ G : L.Sub Unit, rk G = rk A ^ r ∧ (∀ τ > 0, Bound K G τ ((rk A * θ ^ 2) ^ r / τ)) ∧
      ∀ (Ω : Lin) [Tensor Ω] (x : Point L Ω) (y : SitedFieldEmbedding L Ω), dist (x A) (y A) ≤ 2 * (1 - ρ) * rk A → (ρ * rk A) ^ r ≤ rk (x G ⊓ y G) := by
    induction r with
    | zero =>
      refine ⟨⊤, by simp, fun τ t U _ => ?_, by simp⟩
      rw [inf_top_eq, pow_zero, ← sub_le_iff_le_add', le_div_iff₀ t]
      nlinarith [mul_nonneg (rk_nonneg U) (sq_nonneg (τ - 1 / 2)), rk_le_one U]
    | succ r ih =>
      obtain ⟨G, e, b, near⟩ := ih
      obtain ⟨g, o⟩ := exists_on_compl cW G
      have i := (On.indep_compl a o).symm
      refine ⟨perm g G ⊓ A, by simp [i.rk_inf, e, pow_succ], fun τ t U u => ?_, fun Ω _ x y k => ?_⟩
      · refine (Bound.inf rich cW a (fun t t0 h => no (h.exists_frame a t0 pos d d')) d.le (by linarith) p p' t o
          ((b _ (by positivity)).copy g) ((b _ (by positivity)).copy g) U u).trans (add_le_add_right ?_ _)
        convert mul_le_mul_of_nonneg_left slow (show 0 ≤ rk A * (rk A * θ ^ 2) ^ r / θ ^ 2 / τ by positivity) using 1 <;> field_simp <;> ring
      · rw [eq_of_le_of_rk_le (x.inf_le (perm g G) A) (by simp only [(On.indep_compl (x.on a) (x.on o)).symm.rk_inf, x.rk_eq, i.rk_inf, le_rfl]), y.map_inf,
          inf_inf_inf_comm, (On.indep_compl ((On _).inf (x.on a) (y.on a)) ((On _).inf (x.on o) (y.on o))).symm.rk_inf, pow_succ]
        refine mul_le_mul (by simpa only [x.map_perm, y.map_perm, ← Hom.map_inf, Emb.rk_eq] using near Ω x y k) ?_ (by positivity) (rk_nonneg _)
        rw [rk_inf_eq_dist, x.rk_eq, y.rk_eq]; linarith
  obtain ⟨r, small⟩ := exists_pow_lt_of_lt_one (half_pos p0) ((div_lt_one this).2 l)
  obtain ⟨G, e, b, near⟩ := all r
  have k := h (pow_pos p r).le (b _ (pow_pos p r)) fun Ω _ x y _ => near Ω x y
  rw [div_pow, div_lt_iff₀ (pow_pos this r)] at small
  rw [e, show (rk A * θ ^ 2) ^ r / θ ^ r = θ ^ r * rk A ^ r by field_simp; ring, mul_pow] at k
  nlinarith [pow_pos pos r]

theorem exists_packed (p : K.HasPackings) {ι : Type} [Finite ι] [Nonempty ι] (X : L.Sub ι) (cS : S.Countable) : ∃ Y : L.Sub Unit, (K X → K Y) ∧
    ∀ {Ω : Lin} [Tensor Ω] (y : SitedFieldEmbedding L Ω) {G : Ω.Sub Unit}, On S G → rk (y X ⊓ G.pow ι) = Nat.card ι * rk (y Y ⊓ G) := by
  obtain ⟨T, cT, x⟩ := exists_on X
  obtain ⟨Φ, p, k, o⟩ := Class.Ample.exists_packing ⟨⟨K.closed, K.perm_mem⟩, p⟩ ι (cS.union cT)
  refine ⟨pack Φ X, K.pack k, fun y G g => ?_⟩
  have i := On.indep_compl (On.inl g) (y.on o)
  have := (p.hom y.toHom).rk_pack (X := y X ⊓ G.pow ι) (.inf_left (On.indep_compl (On.inr (y.on x)) (y.on o)) (by indep))
  rw [(p.hom y.toHom).packs.pack_inf_pow i.symm, pow_unit] at this
  rw [Hom.map_pack, this, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

theorem Bound.pow (b : Bound K G τ m) (p : K.HasPackings) {ι : Type} [Finite ι] {U : L.Sub ι} (k : K U) :
    rk (U ⊓ G.pow ι) ≤ τ * rk U + Nat.card ι * m := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · simp [rk_eq_zero.1 ((rk_nonneg U).antisymm' (by simpa using rk_le_card U))]
  obtain ⟨S, cS, o⟩ := exists_on G
  obtain ⟨Y, y, e⟩ := exists_packed p U cS
  rw [show rk (U ⊓ G.pow ι) = Nat.card ι * rk (Y ⊓ G) from e (.id L) o, show rk U = Nat.card ι * rk Y by simpa using e (.id L) (On S).top]
  linarith [mul_le_mul_of_nonneg_left (b Y (y k)) (Nat.card ι).cast_nonneg]

inductive Term (S : Set Site)
  | leaf (first : Bool) (g : Equiv.Perm Site) (fix : ∀ s ∈ S, g s = s)
  | top | bot
  | inf (a b : Term S)
  | sup (a b : Term S)

namespace Term

@[simp] def eval (X Y : L.Sub Unit) : Term S → L.Sub Unit
  | leaf b g _ => perm g (bif b then X else Y)
  | top => ⊤
  | bot => ⊥
  | inf a b => a.eval X Y ⊓ b.eval X Y
  | sup a b => a.eval X Y ⊔ b.eval X Y

@[simp] def size : Term S → ℕ
  | inf a b | sup a b => a.size + b.size
  | _ => 1

def total (X Y : L.Sub Unit) (l : List (Term S)) : ℝ := (l.map fun t => rk (t.eval X Y)).sum

theorem eval_map (σ : SitedFieldEmbedding L Ω) (t : Term S) : t.eval (σ X) (σ Y) = σ (t.eval X Y) := by
  induction t with
  | leaf b => cases b <;> simp
  | _ => simp [*]

theorem on_eval (x : On Sᶜ X) (y : On Sᶜ Y) (t : Term S) : On Sᶜ (t.eval X Y) := by
  induction t with
  | leaf b g f => cases b <;> exact on_compl_of_fix ‹_› f
  | _ => rw [eval]; in_class

theorem exc_inf_eval_le_size_mul (o : On S G) (x : On Sᶜ X) (y : On Sᶜ Y) (h : exc (G ⊓ X) B ≤ c) (t : Term S) : exc (G ⊓ t.eval X Y) (t.eval B Y) ≤ t.size * c := by
  have := (exc_nonneg ..).trans h
  induction t with
  | leaf b g f =>
    cases b
    · simpa [excess_eq_zero₂.2 inf_le_right]
    · simpa [← (perm g).excess_hom_eq _ B, On.fixed o f] using h
  | inf a b i j => rw [eval, inf_inf_distrib_left]; exact (excess_inf_inf ..).trans (by simp; linarith)
  | sup a b i j =>
    rw [eval, (On.indep_compl o (on_eval x y a)).inf_sup (On.indep_compl o (on_eval x y b))]; exact (excess_sup_sup ..).trans (by simp; linarith)
  | _ => simpa [excess_eq_zero₂.2 le_top]

theorem exists_rest (α : ℝ) (t : Term S) : ∃ (l : List (Term S)) (c : ℝ),
    ∀ {L : Lin} [Tensor L] {X Y : L.Sub Unit}, rk X = α → rk Y = α → total X Y l = c - rk (t.eval X Y) := by
  induction t with
  | leaf b => exact ⟨[], α, by cases b <;> simp +contextual [total]⟩
  | top => exact ⟨[], 1, by simp [total]⟩
  | bot => exact ⟨[], 0, by simp [total]⟩
  | inf a b i j =>
    obtain ⟨l, c, i⟩ := i; obtain ⟨l', c', j⟩ := j
    refine ⟨sup a b :: (l ++ l'), c + c', fun {L _ X Y} x y => ?_⟩
    simp only [total] at i j; simp [total, i x y, j x y]; linarith [rk_sup_add_inf (a.eval X Y) (b.eval X Y)]
  | sup a b i j =>
    obtain ⟨l, c, i⟩ := i; obtain ⟨l', c', j⟩ := j
    refine ⟨inf a b :: (l ++ l'), c + c', fun {L _ X Y} x y => ?_⟩
    simp only [total] at i j; simp [total, i x y, j x y]; linarith [rk_sup_add_inf (a.eval X Y) (b.eval X Y)]

end Term

def ForPairs (W : Set Site) (α η : ℝ) (p : ∀ {Ω : Lin} [Tensor Ω], Ω.Sub Unit → Ω.Sub Unit → Prop) : Prop :=
  ∀ ⦃Ω : Lin⦄ [Tensor Ω] ⦃X Y : Ω.Sub Unit⦄, On W X → On W Y → rk X = α → rk Y = α → dist X Y ≤ η → p X Y

theorem Frame.le_total (f : Frame K W A δ G B) (p : K.HasPackings) (h : Interpolates K A η π) (cS : S.Countable) (d : Disjoint S W) (o : On S G)
    (a : On W A) {l : List (Term S)} (n : l ≠ []) (k : ForPairs W (rk A) η fun X Y => c ≤ Term.total X Y l) :
    π * c ≤ Term.total B A l + (l.length + π * (l.map fun t => (t.size : ℝ)).sum) * δ := by
  have : NeZero l.length := ⟨by simpa⟩
  have pos : (0 : ℝ) < l.length := Nat.cast_pos.2 (NeZero.pos _)
  obtain ⟨E, -, e⟩ := exists_packed p (.pi fun i : Fin l.length => l[i.1].eval B A) cS
  have r : Term.total B A l = l.length * rk E := by simpa [Term.total, ← Fin.sum_univ_fun_getElem] using e (.id L) (On S).top
  have := h (E := E) (c := rk G * (c - (l.map fun t => (t.size : ℝ)).sum * δ) / l.length) f.pos.le f.bound fun Ω _ x y same near => by
    have u := On.compl (x.on a) d; have v := On.compl (y.on a) d
    have each (t : Term S) : rk G * (rk (t.eval (x A) (y A)) - t.size * δ) ≤ rk (y (t.eval B A) ⊓ x G) := by
      have := t.exc_inf_eval_le_size_mul (x.on o) u v (B := y B) (c := δ * rk G) <| by
        rw [← same B f.mem, ← eq_of_le_of_rk_le (x.inf_le G A) (by simp [(On.indep o a d).rk_inf, (On.indep_compl (x.on o) u).rk_inf])]
        exact (x.excess_spec_le ..).trans f.exc_le
      rw [excess_eq_rank_sub_rank_inf₂, (On.indep_compl (x.on o) (t.on_eval u v)).rk_inf, t.eval_map, x.rk_eq] at this
      linarith [rk_mono (show x G ⊓ t.eval (x A) (y A) ⊓ y (t.eval B A) ≤ y (t.eval B A) ⊓ x G by order)]
    have sum : ∑ i : Fin l.length, rk (y (l[i.1].eval B A) ⊓ x G) = l.length * rk (y E ⊓ x G) := by
      refine ((rk_pi _).symm.trans (congrArg rk ?_)).trans ((e y (x.on o)).trans (by simp))
      ext; simp [forall_and, Unique.forall_iff]
    rw [div_le_iff₀' pos, inf_comm, ← sum]
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => each _)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Fin.sum_univ_fun_getElem]
    gcongr; exacts [rk_nonneg G, (k (x.on a) (y.on a) (x.rk_eq A) (y.rk_eq A) near).trans (Fin.sum_univ_fun_getElem ..).ge]
  rw [← mul_div_assoc, div_le_iff₀ pos] at this
  exact le_of_mul_le_mul_left (by rw [r]; linarith) f.pos

end GaussianFoundations.Motives.Recurrence
