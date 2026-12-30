import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Basic

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)
open Finset
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {Z : Flow} {A : Type} {B : Box Ω Z A} {P'' P' P N' N W : Ω.Sub Unit}
  {φ χ f : Z → ℝ} {E E' : Set Z} {s : Finset A} {σ : Z} {δ ε : ℝ}
variable {e e' : Op Ω}

theorem sum_mul_diag {n} {a b : ℕ → Op Ω} (h : Pairwise fun i j => a i * b j = 0) :
    (∑ i ∈ range n, a i) * ∑ i ∈ range n, b i = ∑ i ∈ range n, a i * b i := by
  rw [sum_mul_sum]; exact sum_congr rfl fun i m => sum_eq_single_of_mem i m fun _ _ n => h n.symm

theorem exists_seq {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) (last : r b b) :
    ∃ (n : ℕ) (x : ℕ → α), x 0 = a ∧ x n = b ∧ ∀ i, r (x i) (x (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => b, rfl, rfl, fun _ => last⟩
  | @head a _ s _ k =>
    obtain ⟨n, x, rfl, e, k⟩ := k
    exact ⟨n + 1, fun i => i.casesOn a x, rfl, e, fun i => by cases i <;> [exact s; exact k _]⟩

namespace Box
variable (B) in
structure Slices (δ : ℝ) where
  n : ℕ
  φ : ℕ → Z → ℝ
  σ : ℕ → Z
  zero : φ 0 = 0
  last : φ n = B.ψ
  layer (i) : Layer B.ψ δ (σ i) (φ i) (φ (i + 1))
  continuous (i) : Continuous (φ i)
  pos (i) : 0 < B.ψ (σ i)

variable (B s) in
theorem exists_slices (p : 0 < δ) (pos : 0 < ε) : ∃ S : B.Slices δ, ∑ i ∈ range S.n, B.stray s (S.σ i) (B.K (S.φ (i + 1))) (B.K (S.φ i)) ≤ ε := by
  obtain ⟨δ', p', k⟩ := B.stray_le s (div_pos pos B.pos)
  have zero := (Rules.IsOpenProfile.zero (Z := Z)).profile
  obtain ⟨z, hz⟩ : ∃ z, 0 < B.ψ z := by have := B.pos; contrapose! this; exact integral_nonpos this
  obtain ⟨n, φ, a, b, l⟩ := exists_seq (r := fun φ χ => ∃ σ, 0 < B.ψ σ ∧ Continuous φ ∧ Layer B.ψ (min δ δ') σ φ χ)
    (Relation.ReflTransGen.mono (fun _ _ ⟨σ, h⟩ => ⟨σ, h.lt, (h.continuous continuous_const B.continuous).1, h.toLayer⟩) _ _
      (exists_steps zero B.profile B.bounded B.profile.1 (lt_min p p')))
    ⟨z, hz, B.continuous, B.profile, B.profile, le_rfl, by simpa using zero, by simp [p.le, p'.le], by simp⟩
  choose σ m c l using l
  refine ⟨⟨n, φ, σ, a, b, fun i => (l i).mono (by simp), c, m⟩, (sum_le_sum fun i _ => k ((l i).mono (by simp))).trans_eq ?_⟩
  simp only [fun i => Rules.mass_sub (l i).right (l i).left, ← mul_sum]
  simp [sum_range_sub fun i => mass (φ i), -sum_sub_distrib, a, b, B.pos.ne']

theorem exists_splits {X : ℕ → Ω.Sub Unit} (h : ∀ i, B.IsMod (X (i + 1)) (X i)) :
    ∃ e : ℕ → Op Ω, OrthogonalIdempotents e ∧ ∀ i, B.Splits (e i) (X (i + 1)) (X i) := by
  choose p idem range off using fun i => exists_idem_off B.spare_countable (h i).2.1
  let q (i : ℕ) : Op Ω := i.rec (p 0) fun i x => p (i + 1) * x
  have anti := antitone_nat_of_succ_le fun i => (h i).le
  have le i : (q i).range ≤ X i := by cases i <;> [exact (range 0).le; exact Op.range_mul_le.trans (range _).le]
  have fix i {x : Op Ω} (l : x.range ≤ X i) : q i * x = x := by
    have := (range_le_idem (idem i)).1 (l.trans (range i).ge)
    induction i with
    | zero => exact this
    | succ i k =>
      have l := l.trans (h i).le
      exact (mul_assoc (p _) (q i) x).trans (by rwa [k l ((range_le_idem (idem i)).1 (l.trans (range i).ge))])
  have mul i j : q i * q j = q (max i j) := by
    obtain l | l := le_total i j
    · rw [max_eq_right l, fix i ((le j).trans (anti l))]
    rw [max_eq_left l]
    induction l with
    | refl => exact fix j (le j)
    | step _ k => exact (mul_assoc ..).trans (congrArg _ k)
  have lies i : q i ∈ lying (Op Ω) B.spareᶜ := by induction i <;> [exact off 0; exact Subring.mul_mem _ (off _) ‹_›]
  have rg i : (q i).range = X i := (le i).antisymm (by rw [← range, ← fix i (range i).le]; exact Op.range_mul_le)
  clear_value q
  have o : OrthogonalIdempotents fun i => q i - q (i + 1) := OrthogonalIdempotents.iff_mul_eq.2 fun i j => by
    simp only [mul_sub, sub_mul, mul]
    obtain l | rfl | l := lt_trichotomy i j
    · simp [l.le, l.ne, Nat.succ_le_of_lt l, l.le.trans j.le_succ]
    · simp
    · simp [l.le, l.ne', Nat.succ_le_of_lt l, l.le.trans i.le_succ]
  refine ⟨_, o, fun i => ⟨o.idem i, Subring.sub_mem _ (lies _) (lies _), fun v m => ?_, le_antisymm (sup_le ?_ (h i).le) ?_⟩⟩
  · obtain ⟨a, e⟩ := Op.mem_range.1 ((rg _).ge m)
    rw [Op.mem_ker, ← e, ← Op.mul_apply, sub_mul, mul, mul]; simp
  · rw [← rg, range_le_idem (by simp [mul])]; simp [mul_sub, mul]
  · simpa [rg] using Op.range_add_le (x := q i - q (i + 1)) (y := q (i + 1))

namespace Splits
theorem norm_eq (h : B.Splits e P' P) : ‖e‖ = rk P - rk P' := by
  have : e.range ⊓ P' = ⊥ := le_bot_iff.1 fun v m => mem_bot.2 <| funext fun _ =>
    ((Op.mem_range_idem h.idem).1 m.1).symm.trans (Op.mem_ker.1 (h.le_ker m.2))
  have k := rk_sup_add_inf e.range P'
  rw [this, h.sup, rk_bot, Op.rk_range] at k; linarith

theorem _root_.FormsAsCovers.Period.Pieces.Box.commute_fast (l : Lies B.spareᶜ e) (σ a) : Commute (B.fast σ a) e := Apart.commute ⟨_, B.lies_fast σ a, l⟩

theorem sum_le (h : B.Splits e P' P) : ∑ a ∈ s, ‖e * B.slow a * e - e * B.fast σ a‖ ≤ B.stray s σ P' P := Finset.sum_le_sum fun a _ => by
  rw [show e * B.slow a * e - e * B.fast σ a = e * ((B.slow a - B.fast σ a) * e) by
    simp [sub_mul, mul_sub, (commute_fast h.off σ a).eq, ← mul_assoc, h.idem], ← Op.rk_range, ← img_range, rk_img, ← img_range]
  exact excess_mono₃ (img_mono (le_sup_left.trans h.sup.le)) h.le_ker

theorem exists_iso (h : B.Splits e P' P) (k : B.Splits e' N' N) (r : ‖e‖ = ‖e'‖) (s σ) : ∃ θ, Lies B.spareᶜ θ ∧ e' * θ = θ ∧ θ * e = θ ∧ ‖e‖ ≤ ‖θ‖ ∧
    ∑ a ∈ s, ‖θ * (e * B.slow a * e) - e' * B.slow a * e' * θ‖ ≤ B.stray s σ P' P + B.stray s σ N' N := by
  obtain ⟨θ, o, u, v, n⟩ : ∃ θ, Lies B.spareᶜ θ ∧ e' * θ = θ ∧ θ * e = θ ∧ ‖e‖ ≤ ‖θ‖ := by
    obtain ⟨α, β, a, b, d, -⟩ := exists_equivalent k.idem h.idem r.symm
    obtain ⟨g, f, l⟩ := (lies_prod.2 ⟨h.off, k.off⟩).exists_copy B.spare_countable (Nominal.lies α)
    obtain ⟨f, f'⟩ : g • e = e ∧ g • e' = e' := Prod.ext_iff.1 f
    refine ⟨g • α, l, by rw [← f', ← smul_mul', d], by rw [← f, ← smul_mul', ← b, ← mul_assoc, a, d], ?_⟩
    rw [rank_smul, ← b]; exact rank_mul_le_right ..
  refine ⟨θ, o, u, v, n, ?_⟩
  grw [← h.sum_le, ← k.sum_le, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => .trans ?_ (add_le_add (rank_mul_le_right θ _) (rank_mul_le_left _ θ))
  refine le_of_eq_of_le ?_ (norm_sub_le ..)
  rw [mul_sub, sub_mul, ← mul_assoc θ e, v, mul_assoc e' (B.fast σ a), commute_fast o, ← mul_assoc e' θ, u, sub_sub_sub_cancel_right]

end Splits

namespace Graded
@[simps n bot top] def of (n : ℕ) {bot top : ℕ → Ω.Sub Unit} (h : ∀ i, B.IsMod (bot i) (top i)) (chain : ∀ i, top (i + 1) ≤ bot i) : B.Graded :=
  have k : ∃ e : ℕ → Op Ω, OrthogonalIdempotents e ∧ ∀ i, B.Splits (e i) (bot i) (top i) := by
    let X j := if j % 2 = 0 then top (j / 2) else bot (j / 2)
    have u i : X (2 * i) = top i := by simp [X]
    have v i : X (2 * i + 1) = bot i := by simp [X, Nat.mul_add_div]
    obtain ⟨e, o, k⟩ := B.exists_splits (X := X) fun j => by
      obtain ⟨i, rfl | rfl⟩ := j.even_or_odd'
      · rw [u, v]; exact h i
      · rw [v, show 2 * i + 1 + 1 = 2 * (i + 1) from rfl, u]; exact ⟨(h _).2, (h _).1, chain i⟩
    exact ⟨fun i => e (2 * i), ⟨fun _ => o.idem _, fun _ _ _ => o.ortho (by omega)⟩, fun i => by simpa only [u, v] using k (2 * i)⟩
  ⟨n, bot, top, h, chain, k.choose, k.choose_spec.1, k.choose_spec.2⟩

variable (G : B.Graded) {H : B.Graded} {a : A}

theorem idem : G.total * G.total = G.total := G.orth.isIdempotentElem_sum

theorem norm_total : ‖G.total‖ = ∑ i ∈ range G.n, ‖G.e i‖ := by
  rw [total, sum_range, sum_range]; exact norm_sum_orth (G.orth.embedding Fin.valEmbedding)

theorem sum_mul {x y : ℕ → Op Ω} (n) (h : ∀ i, x i * G.e i = x i) (k : ∀ i, G.e i * y i = y i) :
    (∑ i ∈ range n, x i) * ∑ i ∈ range n, y i = ∑ i ∈ range n, x i * y i :=
  sum_mul_diag fun i j n => by dsimp only; rw [← h, ← k, mul_assoc, ← mul_assoc (G.e i), G.orth.ortho n]; simp

@[simp] theorem e_mul (i) : G.e i * G.e i = G.e i := G.orth.idem i

theorem Alike.nearIso {G : B.Graded} (h : G.Alike s ε H) : NearIso ε G.total H.total (fun a : s => G.act a) fun a => H.act a :=
  h.imp fun _ h => ⟨h.2.1, by rw [← sum_coe_sort s] at h; exact h.2.2⟩

theorem alike (n : H.n = G.n) (r : ∀ i, rk (G.top i) - rk (G.bot i) = rk (H.top i) - rk (H.bot i)) {σ : ℕ → Z}
    (l : ∑ i ∈ range G.n, (B.stray s (σ i) (G.bot i) (G.top i) + B.stray s (σ i) (H.bot i) (H.top i)) ≤ ε) : G.Alike s ε H := by
  simp only [← (G.splits _).norm_eq, ← (H.splits _).norm_eq] at r
  choose θ o u v le k using fun i => (G.splits i).exists_iso (H.splits i) (r i) s (σ i)
  refine ⟨∑ i ∈ range G.n, θ i, (lying (Op Ω) _).sum_mem fun i _ => o i, ?_, ?_⟩
  · simp only [total, n, H.sum_mul _ H.e_mul u, u, G.sum_mul _ v G.e_mul, v]
  have a : ‖G.total‖ ≤ ‖∑ i ∈ range G.n, θ i‖ := by
    rw [norm_total, sum_range, sum_range, norm_sum_blocks (G.orth.embedding Fin.valEmbedding) (H.orth.embedding Fin.valEmbedding) (by simp [u, v])]
    exact sum_le_sum fun _ _ => le _
  have b : ‖H.total‖ = ‖G.total‖ := by simp only [norm_total, n, r]
  suffices ∑ a ∈ s, ‖(∑ i ∈ range G.n, θ i) * G.act a - H.act a * ∑ i ∈ range G.n, θ i‖ ≤ ε by linarith
  refine .trans ?_ ((sum_le_sum fun i _ => k i).trans l)
  rw [sum_comm]; refine sum_le_sum fun a _ => ?_
  rw [act, act, n, G.sum_mul _ v (by simp [← mul_assoc]), H.sum_mul _ (by simp [mul_assoc]) u, ← sum_sub_distrib]
  exact norm_sum_le ..

end Graded

theorem IsMod.graded (h : B.IsMod P' P) (s : Finset A) (pos : 0 < ε) : ∃ (G : B.Graded) (σ : ℕ → Z),
    G.top 0 = P ∧ G.top G.n = P' ∧ (∀ i, G.bot i = G.top (i + 1) ∧ 0 < B.ψ (σ i)) ∧
    ∑ a ∈ s, ‖G.act a - ∑ i ∈ range G.n, G.e i * B.fast (σ i) a‖ ≤ ε := by
  obtain ⟨S, l⟩ := B.exists_slices s one_pos pos
  let G := Graded.of S.n (fun i => h.layer (S.layer i)) fun _ => le_rfl
  refine ⟨G, S.σ, by simp [G, Box.cut, S.zero, h.le], by simp [G, Box.cut, S.last], fun i => ⟨rfl, S.pos i⟩, ?_⟩
  simp only [Graded.act, ← sum_sub_distrib]
  grw [sum_le_sum fun _ _ => norm_sum_le .., sum_comm, ← l]
  exact sum_le_sum fun i _ => (G.splits i).sum_le.trans h.stray_cut

end Box
end FormsAsCovers.Period.Pieces
