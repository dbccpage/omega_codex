import Gln.GaussianModel.TensorProducts.Cycles.Tube.StandardLatticeCoordinates

noncomputable section
open GaussianTensorProducts.Cycle GaussianTensorProducts.Cycle.Tube
namespace GaussianTensorProducts.Theory
open Grand Grand.𝔸 Grand.Limit
open Grand.Chain (join origin)

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R B α : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : ι → P → Chain n} {x E U W ϑ : ι → P → ℝ}
  {S : ι → Set P} {X Z : ι → Loc P} {F : ι → GL (Fin n) 𝔸 → ℂ}

variable (𝒯 c x U) in
structure Charted : Prop where
  slim : 𝒯.Slim U
  out : ∃ a b : Fin n → ι → P → ℝ, (∀ j, 𝒯.IsAge U x (a j)) ∧ (∀ j, 𝒯.IsTailHalfBelow U x (b j)) ∧ ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p →
    ∀ σ, 0 < densityTime (c i p) σ → x i p = finish (c i p) σ → Coords (c i p) σ (a · i p) (b · i p)

theorem IsAge.of_shift (h : 𝒯.IsAge U (fun i p => x i p - W i p) E) (s : 𝒯.Slim U) (z : 𝒯.Null fun i => dv (W i)) : 𝒯.IsAge U x E :=
  h.imp fun _ => .imp_right (.imp_left fun k => (k.sub (z.mul (.cut s))).congr fun i => by rw [divisor_sub₂]; ring)

theorem IsTailHalfBelow.of_shift (h : 𝒯.IsTailHalfBelow U (fun i p => x i p - W i p) E) (z : 𝒯.Null fun i => dv (W i)) : 𝒯.IsTailHalfBelow U x E :=
  let ⟨B, θ, δ, g, a, b, k, e⟩ := h; ⟨B, θ, δ, g, a, b, (k.add (z.mul a.tame)).congr fun i => by rw [divisor_sub₂]; ring, e⟩

theorem IsCut.charted (h : 𝒯.IsCut c (width n R B) x) (b : Bounded R B) (s : 𝒯.Slim U) {g : ι → GL (Fin n) ℝ} (small : ∀ i, IsSmall (B i) (g i))
    (lasts : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → ∃ u, Plain u ∧ Lasts (c i p) (g i * u) (x i p - U i p) (x i p)) : 𝒯.Charted c x U := by
  have f (i) : Framed (𝒯.levels c i) (big (B i)) (join (g i) 1) := ⟨fun j k => (small i j k).imp (·.trans (le_big _)) (·.trans (le_big _)), 1,
    ⟨one_ne_zero, fun p m => (one_away (h.sharp.pos i p m).choose_spec).2⟩, by simpa using one_le_big _, den_join⟩
  have k := h.smul b.big f Bounded.self.big fun i => by
    have := one_le_big (R i)
    grw [← le_width, show big (R i) + 1 ≤ 2 * big (R i) by linarith, ← sub_nonneg]; ring_nf; positivity
  have moved (i p) (m : p ∈ 𝒯.good i) (z) := (lasts i p m z).imp fun _ => And.imp_right fun L =>
    sub_right_comm (x i p) (U i p) _ ▸ L.smul (h.sharp.pos i p m).choose_spec
  have unit := Null.unit (𝒯 := 𝒯) (h.chains.unit · _) (h.chains.size (Ages.bounded_gauge b.big (fun _ m => m.1 rfl) f (origin n)))
  refine ⟨s, _, _, fun j => (isAge k s moved j).of_shift s unit, fun j => (isTailHalfBelow_coordinate k s moved j).of_shift unit, fun i p m z σ pos e => ?_⟩
  obtain ⟨q, leg⟩ := h.sharp.pos i p m
  obtain ⟨u, plain, L⟩ := moved i p m z
  have mem := L.mem (t := x i p - min (U i p) (densityTime (c i p) σ) - (c i p).G (join (g i) 1 • origin n)) (by grind) (by grind)
  have ne := FormsAsCovers.Graph.GraphBandOrders.densityTime_ne_zero.2 ⟨_, mem⟩
  rw [den_join.timesAt leg (one_away leg), Set.mem_preimage, sub_add_cancel] at mem
  obtain rfl := FormsAsCovers.Graph.GraphBandOrders.position_eq (σ' := σ) mem (mem_timesAt.2 (by clear * - e pos z; grind))
  obtain ⟨y, A, o, eq⟩ := L.coords plain (q := q) (by simpa) (by rw [den_join.finish leg (one_away leg) ne, e])
  exact ⟨_, (den_join.at_iff leg (one_away leg)).1 A, by rw [position_add, o, add_comm], by simpa only [mul_inv_rev, mul_smul] using eq⟩

namespace StaysAtBoundedLattice
variable (h : 𝒯.StaysAtBoundedLattice c B α x E)
include h

theorem exists_charts (w : 𝒯.Slim W) : ∃ (s : ι → Finset (GL (Fin n) ℝ)) (U : (Σ i, s i) → P → ℝ), Bounded R (fun i => ((s i).card : ℝ)) ∧
    (𝒯.terms s).Charted (c ·.1) (x ·.1) U ∧ ∀ i, ∀ p ∈ 𝒯.good i, (∀ a, U ⟨i, a⟩ p ≤ W i p) ∧ (p ∈ tube (c i) (B i) (α i) → ∃ a, min (W i p) (E i p) ≤ U ⟨i, a⟩ p) := by
  have b := h.bounded
  have n0 := n.cast_nonneg (α := ℝ)
  obtain ⟨η, z, plain⟩ : ∃ η > 0, ∀ A, Within η (A - 1) → ∃ u : GL (Fin n) ℝ, u.1 = A ∧ Plain u := let ⟨η, z, k⟩ := near_one n (fine_pos (n := n))
    ⟨_, lt_min z fine_pos, fun A w => let ⟨u, e, a, b⟩ := k A (w.mono inf_le_left); ⟨u, e, e ▸ w.mono inf_le_right, a, e ▸ b⟩⟩
  obtain ⟨K, bK, pos, le⟩ : ∃ K : ι → ℝ, Bounded R K ∧ (∀ i, 0 < K i) ∧ ∀ i, n * (big (B i) * ((K i)⁻¹ + (K i)⁻¹)) ≤ η :=
    ⟨fun i => 2 * (n + 1) / η * big (B i), by bounded, fun i => mul_pos (by positivity) (big_pos _), fun i => by have := big_pos (B i); field_simp; linarith⟩
  choose s card small net using fun i => exists_net n (B i) (inv_pos.2 (pos i))
  have cut := h.isCut.comp (Sigma.fst (β := fun i => s i))
  have wide (i) : n * big (B i) + 1 ≤ width n R B i := by have := big_pos (B i); grw [← lt_width]; gcongr <;> nlinarith
  replace card : Bounded R fun i => ((s i).card : ℝ) := ((((Bounded.const 2).mul (b.big.mul bK).ceil).add (.const 1)).pow n |>.pow n).of_nonneg (by simp) (by simpa using card)
  obtain ⟨U, slim, spec⟩ := cut.exists_first (L := fun k => big (B k.1)) ((w.min h.slim).comp Sigma.fst) (bK.comp Sigma.fst) (wide ·.1)
    (fun k => {g | IsSmall (B k.1) g ∧ |site g.1 - α k.1| ≤ 1 / 3 ∧ Within (K k.1)⁻¹ (g.1 - k.2.1.1)}) fun _ _ m => (tall_big_of_isSmall m.1).1
  refine ⟨s, U, card, IsCut.charted (B := fun k : Σ i, s i => B k.1) (g := (·.2.1)) cut (b.comp Sigma.fst) slim (fun k => small k.1 _ k.2.2) fun k p m z => ?_,
    fun i p m => ⟨fun a => (spec ⟨i, a⟩ p m).1.trans inf_le_left, fun ⟨σ, near, reach⟩ => ?_⟩⟩
  · obtain ⟨g, ⟨-, near, x⟩, A, y, sub⟩ := (spec k p m).2.2 z
    have key {A} (y : Within (K k.1)⁻¹ (A - g.1)) : ∃ u, (k.2.1 * u).1 = A ∧ Plain u :=
      (plain _ (((tall_big_of_isSmall (small k.1 _ k.2.2)).quotient (A := A) (x.add (by rwa [sub_sub_sub_cancel_right]))).mono (le k.1))).imp
        fun u => And.imp_left fun e => by rw [Units.val_mul, e, Units.mul_inv_cancel_left]
    obtain ⟨u, rfl, a⟩ := key (y.mono (by rw [← one_div, le_div_iff₀' (pos _)]; exact mul_exp_neg_le _))
    obtain ⟨u', e, a'⟩ := key (A := g.1) fun _ _ => by simp [(pos _).le]
    have l := (le_min_iff.1 (spec k p m).1).2
    obtain ⟨g', -, near', L⟩ := h.lasts.choose_spec.2 k.1 p m (z.trans_le l)
    rw [← e, site_mul] at near
    exact ⟨u, a, Lasts.rebase ⟨L.sharp, sub_lt_self _ z, L.time, fun _ => L.eq (by linarith)⟩ sub
      (by rw [site_mul]; linarith [abs_le.1 near, abs_le.1 near', abs_le.1 a.site, abs_le.1 a'.site])⟩
  obtain ⟨z, g, x, rfl, e⟩ := reach.exists_span
  obtain ⟨a, mem, y⟩ := net i g x
  exact ⟨⟨a, mem⟩, le_trans (by simp [h.eq i p m _ near reach])
    ((spec ⟨i, a, mem⟩ p m).2.1 _ g ⟨x, near, y⟩ (e _ (mem_timesAt.2 ⟨le_rfl, sub_lt_self _ z⟩)).ge)⟩

theorem glue (w : 𝒯.Slim W) (l : 𝒯.Lives S X) (t : 𝒯.Tame Z) (test : ∀ V, 𝒯.Slim V → 𝒯.IsTest V Z)
    (le : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → 0 < W i p → W i p ≤ E i p ∧ p ∈ tube (c i) (B i) (α i))
    (chart : ∀ {κ : Type} (e : κ → ι) U, (𝒯.comp e).Charted (c <| e ·) (x <| e ·) U → (∀ k, ∀ p ∈ 𝒯.good (e k), U k p ≤ W (e k) p) →
      (𝒯.comp e).NullOff (fun k => (S (e k))ᶜ) fun k => cut (U k) * Z (e k)) : 𝒯.Null fun i => X i * cut (W i) * Z i := by
  obtain ⟨s, U, b, C, spec⟩ := h.exists_charts w
  let e (k : Σ i, (s i).attach) : Σ i, s i := ⟨k.1, k.2.1⟩
  replace b : Bounded R fun i => ((s i).attach.card : ℝ) := by simpa
  have v := w.min (Slim.sum_finset (U := fun i a => U ⟨i, a⟩) b (C.slim.comp e))
  have a := (test _ v).off_sum (U := fun i a => U ⟨i, a⟩) (S := fun i => (S i)ᶜ) b (C.slim.comp e) ((chart _ U C fun k p m => (spec k.1 p m).1 k.2).comp e)
    (Below.refl.of_le fun i p m => (abs_of_nonneg (v.nonneg i p m)).trans_le inf_le_right)
  refine ((a.beside l).add (((l.mul (.layer w v)).null fun i p m k => k.2 (min_eq_left ?_).symm).mul t)).congr fun i => by ring
  obtain z | z := le_or_gt (W i p) 0
  · exact z.trans ((v.nonneg i p m).trans inf_le_right)
  obtain ⟨a, y⟩ := (spec i p m).2 (le i p m k.1 z).2
  rw [min_eq_left (le i p m k.1 z).1] at y
  exact y.trans (Finset.single_le_sum (fun a _ => C.slim.nonneg ⟨i, a⟩ p m) (Finset.mem_attach ..))

end StaysAtBoundedLattice

theorem exists_ends (n : ℕ) (b : Bounded R B) : ∀ᶠ Q in wide R, ∀ (𝒯 : Theory R P) (c : ι → P → Chain n) y α, 𝒯.Ready c Q y →
    ∃ u E, 𝒯.Slim u ∧ 𝒯.Ends c B α (fun i p => y i p - u i p) E :=
  (exists_staysAtBoundedLattice_of_ready n b).mono fun _ h 𝒯 c y α k => let ⟨u, E, s, S⟩ := h 𝒯 c y α k; ⟨u, E, s, S.ends⟩

namespace Ends
variable (h : 𝒯.Ends c B α x E)
include h

theorem unique {x' E' i p} (k : 𝒯.Ends c B α x' E') (m : p ∈ 𝒯.good i) : p ∈ tube (c i) (B i) (α i) → x i p = x' i p ∧ E i p = E' i p
  | ⟨σ, a, b⟩ => by simp [h.eq i p m σ a b, k.eq i p m σ a b]

theorem exists_cong (l : 𝒯.Lives (fun i => tube (c i) (B i) (α i)) X) : ∃ x' E', 𝒯.StaysAtBoundedLattice c B α x' E' ∧
    𝒯.Cong X (fun i => dv (x i)) (fun i => dv (x' i)) ∧ 𝒯.Cong X (fun i => dv (E i)) fun i => dv (E' i) := by
  obtain ⟨u, U, s, S, -⟩ := h.exists_staysAtBoundedLattice_of_ends
  have key {v v'} (a : 𝒯.Good v) (b : 𝒯.Good v') (k) (e : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ tube (c i) (B i) (α i) → v i p = v' i p) :
      𝒯.Cong X (fun i => dv (v i)) fun i => dv (v' i) :=
    ⟨.dv a, .dv b, ((l.mul (.vertical (a.sub b) k)).null fun i p m z => z.2 (sub_eq_zero.2 (e i p m z.1))).congr fun _ => by rw [divisor_sub₂]⟩
  exact ⟨_, _, S, key h.isCut.good S.isCut.good (s.vertical.congr (by simp)) fun _ _ m t => (h.unique S.ends m t).1,
    key h.slim.good S.slim.good (h.slim.vertical.sub S.slim.vertical) fun _ _ m t => (h.unique S.ends m t).2⟩

theorem null_stop (l : 𝒯.Lives (fun i => tube (c i) (B i) (α i)) X) : 𝒯.Null fun i => X i * cut (E i) * dv (x i) ^ n := by
  obtain ⟨y, V, S, k, -⟩ := h.exists_cong l
  have g := S.isCut.good
  refine ((S.glue (Z := fun i => dv (y i) ^ n) h.slim l (by tame) (by tame) (fun _ _ m t _ => ⟨(h.unique S.ends m t).2.le, t⟩)
    fun e U ⟨s, _, _, _, b, eq⟩ _ => ?_).add
    ((k.pow n).null.mul (.cut h.slim))).congr fun _ => by ring
  simpa using s.off_stop (s := .univ) (T := fun k => (tube (c (e k)) (B (e k)) (α (e k)))ᶜ) (g.comp e) (fun j _ => b j) fun i p m t z => by
    obtain ⟨σ, near, reach⟩ := not_not.1 t
    obtain ⟨_, A, -, o⟩ := eq i p m z σ reach.dwell_pos (S.eq _ p m σ near reach).1
    exact (exists_young A.stays.mirror).imp fun j e => ⟨Finset.mem_univ _, (o j).2.trans e⟩

theorem null_start (l : 𝒯.Lives (fun i => tube (c i) (B i) (α i)) X) : 𝒯.Null fun i => X i * cut (E i) * (dv (x i) - dv (E i)) ^ n := by
  obtain ⟨y, V, S, k, k'⟩ := h.exists_cong l
  have g := S.isCut.good; have v := S.slim
  refine ((S.glue (Z := fun i => (dv (y i) - dv (V i)) ^ n) h.slim l (by tame) (by tame) (fun _ _ m t _ => ⟨(h.unique S.ends m t).2.le, t⟩)
    fun e U ⟨s, _, _, a, _, eq⟩ _ => ?_).add
    (((k.sub k').pow n).null.mul (.cut h.slim))).congr fun _ => by ring
  simpa using s.off_start (s := .univ) (T := fun k => (tube (c (e k)) (B (e k)) (α (e k)))ᶜ) (g.comp e) (v.comp e) (fun j _ => a j) fun i p m t z => by
    obtain ⟨σ, near, reach⟩ := not_not.1 t
    obtain ⟨_, A, rfl, o⟩ := eq i p m z σ reach.dwell_pos (S.eq _ p m σ near reach).1
    simp only at o
    simpa [o, (S.eq _ p m _ near reach).2, A.dwell_eq (h.isCut.sharp.pos _ p m).choose_spec, A.stays.age_nonneg] using exists_young A.stays

theorem null_wall (s : 𝒯.Slim W) (l : 𝒯.Lives S X) (le : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → 0 < W i p → W i p ≤ E i p ∧
      ∃ σ τ, |σ - α i| ≤ 1 / 3 ∧ Reaches (B i) (c i p) σ ∧ Obeys (c i p) τ ∧ E i p + W i p ≤ τ σ) :
    𝒯.Null fun i => X i * cut (W i) * theta (dv (x i)) (dv (x i) - dv (E i)) n := by
  obtain ⟨y, V, N, k, k'⟩ := h.exists_cong ((l.mul (.cut s)).mono fun i p m z => let ⟨_, σ, _, a, b, _⟩ := le i p m z.1 z.2; ⟨σ, a, b⟩)
  have g := N.isCut.good; have v := N.slim
  refine ((N.glue (Z := fun i => theta (dv (y i)) (dv (y i) - dv (V i)) n) s l (by tame) (by tame) (fun i p m t z => ?_) fun e U ⟨s, _, _, a, b, eq⟩ low => ?_).add
    (k.theta (k.sub k') n).null).congr fun _ => by ring
  · obtain ⟨l, σ, -, a, b, -⟩ := le i p m t z
    exact ⟨l.trans_eq ((h.eq i p m σ a b).2.trans (N.eq i p m σ a b).2.symm), σ, a, b⟩
  simpa using s.off_wall (s := .univ) (T := fun k => (S (e k))ᶜ) (g.comp e) (v.comp e) (fun j _ => a j) (fun j _ => b j) fun i p m t z => by
    obtain ⟨-, σ, τ, near, reach, obeys, top⟩ := le _ p m (not_not.1 t) (z.trans_le (low i p m))
    obtain ⟨f, A, rfl, o⟩ := eq i p m z σ reach.dwell_pos (N.eq _ p m σ near reach).1
    simp only [(h.eq _ p m _ near reach).2, (N.eq _ p m _ near reach).2, A.dwell_eq (h.isCut.sharp.pos _ p m).choose_spec] at o top ⊢
    simp only [o, Finset.mem_univ, true_and, true_imp_iff]
    exact ⟨by simp [A.stays.age_nonneg], by simpa using exists_young A.stays, exists_young A.stays.mirror,
      fun j lt => (obeys f A.stays).lt j (lt.trans_le (by linarith [low i p m]))⟩

end Ends

theorem Weighs.isTest (h : 𝒯.Weighs c B α x E F) (u : 𝒯.Under α ϑ) (obeys : ∀ i, ∀ p ∈ 𝒯.good i, Obeys (c i p) (tau p)) :
    𝒯.IsTest ϑ fun i => test n (fun p => weight (F i) (c i p)) (x i) (E i) := by
  have a := h.slim; have b := u.slim
  refine h.label.isTest_test h.isCut.good b (h.ends.null_wall (by tame) h.label.lives fun i p m z pos => ⟨inf_le_left, ?_⟩)
  obtain ⟨σ, near, reach⟩ := h.mem_tube m z.1
  have ⟨g, _, s, e⟩ := reach
  obtain ⟨j, l⟩ := (obeys i p m _ s).le
  have := u.le i p m σ near (e ▸ (l.trans_lt' (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg s.duration_pos (s.age_nonneg _)) (s.mirror.age_nonneg _))).ne')
  exact ⟨σ, _, near, reach, obeys i p m, by clear * - this pos; grind⟩

end GaussianTensorProducts.Theory
