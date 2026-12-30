import Gln.GaussianModel.RationalPoints.Construction.Transport.GridRowSections
import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open LineBundle Lin.Sub Function
open Finset (range univ)
variable {k : Type} [Field k] {L : Lin} [Module k L.M] [Linear k L] {ι F σ : Type} [Finite ι] [Finite F] [Fintype σ] [DecidableEq σ]

def component (C : σ → L.Sub Unit) (a : σ) (N : L.Sub F) : L.Sub F := (N ⊔ (univ.erase a).sup fun b => (C b).pow F) ⊓ (C a).pow F

structure Projects (C : σ → L.Sub Unit) (π : σ → Module.End k L.M) : Prop where
  eq {a b v} : (fun _ => v) ∈ C b → π a v = if a = b then v else 0

variable {C : σ → L.Sub Unit} {π : σ → Module.End k L.M}

variable (k) in
theorem exists_projects [Ranked L] (h : rk (univ.sup C) = ∑ a, rk (C a)) : ∃ π : σ → Module.End k L.M, Projects C π := by
  let V (X : L.Sub Unit) := (X.toSubmodule k).comap (LinearMap.pi fun _ => .id)
  have le (s : Finset σ) : rk (s.sup C) ≤ ∑ a ∈ s, rk (C a) := Finset.apply_sup_le_sum (f := rk) rk_bot (rk_sup_le ..) _
  have apart (a) : Disjoint (V ((univ.erase a).sup C)) (V (C a)) := Submodule.disjoint_def.2 fun v m m' => by
    have e := rk_sup_add_inf (C a) ((univ.erase a).sup C)
    rw [← Finset.sup_insert, Finset.insert_erase (Finset.mem_univ a), h, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at e
    have zero : C a ⊓ (univ.erase a).sup C = ⊥ := rk_eq_zero.1 ((rk_nonneg _).antisymm' (by linarith [le (univ.erase a)]))
    exact congrFun (mem_bot.1 (zero.le (mem_inf.2 ⟨m', m⟩))) ()
  choose U l c using fun a => (apart a).exists_isCompl
  refine ⟨fun a => LinearMap.ofIsCompl (c a) 0 (Submodule.subtype _), ⟨fun {a b v} m => ?_⟩⟩
  split
  · subst a; exact LinearMap.ofIsCompl_apply_right (c b) ⟨v, m⟩
  · exact LinearMap.ofIsCompl_apply_left (c a) ⟨v, l a (Finset.le_sup (f := C) (by simpa [eq_comm]) m)⟩

omit [Module k L.M] [Linear k L] [Fintype σ] in
theorem sup_induction {s : Finset σ} {X : σ → L.Sub F} {p : (F → L.M) → Prop} (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (h : ∀ a ∈ s, ∀ x ∈ X a, p x) : ∀ x ∈ s.sup X, p x :=
  Finset.sup_induction (p := fun X : L.Sub F => ∀ x ∈ X, p x) (by simpa) (fun _ a _ b _ m => let ⟨x, u, y, v, e⟩ := mem_sup.1 m; e ▸ add x y (a x u) (b y v)) h

namespace Projects
omit [Linear k L]
variable (h : Projects C π) {N : L.Sub F} {X : σ → L.Sub F} {x y : F → L.M} {a : σ}
include h

theorem exists_eq (m : y ∈ component C a N) : ∃ x ∈ N, ∀ i, y i = π a (x i) := by
  obtain ⟨x, n, z, o, e⟩ := mem_sup.1 m.1
  have := sup_induction (p := fun z => ∀ i, π a (z i) = 0) (by simp) (by simp +contextual)
    (fun b e z m i => (h.eq (mem_pow.1 m i)).trans (ite_eq_right (Finset.ne_of_mem_erase e).symm)) z o
  exact ⟨x, n, fun i => ((h.eq (a := a) (mem_pow.1 m.2 i)).trans (ite_eq_left rfl)).symm.trans (by simp [← e, this])⟩

theorem mem_and_sum : ∀ x ∈ univ.sup fun b => X b ⊓ (C b).pow F, (∀ a, (fun i => π a (x i)) ∈ X a ⊓ (C a).pow F) ∧ ∀ i, ∑ a, π a (x i) = x i :=
  sup_induction (by simp) (fun x y u v => ⟨fun a => by simpa only [Pi.add_def, map_add] using add_mem (u.1 a) (v.1 a), by simp [Finset.sum_add_distrib, u.2, v.2]⟩)
    fun b _ x m => by
      simp only [h.eq (mem_pow.1 m.2 _)]
      exact ⟨fun a => by by_cases e : a = b <;> simp only [e, ite_true, ite_false, m, fun_zero_mem], by simp⟩

omit h in
theorem mem_component (n : x ∈ N) (c : ∀ a, (fun i => π a (x i)) ∈ (C a).pow F) (s : ∀ i, ∑ a, π a (x i) = x i) : (fun i => π a (x i)) ∈ component C a N :=
  ⟨mem_sup.2 ⟨x, n, _, neg_mem (sum_mem fun b m => Finset.le_sup (f := fun b => (C b).pow F) m (c b)), by ext; simp [s]⟩, c a⟩

end Projects

variable [Ground k] {m n : ℕ+} {ℓ : ℕ} [NeZero ℓ] {i : Fin 2} {ξ twist : LineBundle (Torus k)}

theorem Fibres.Rows.linear {lo hi lo' hi' : Torus k → L.Sub ι} {N N' : L.Sub ((Mesh k ℓ × offsets k m) × ι)} (h : Rows ⟨lo, hi, twist⟩ i n ξ N) (f : Module.End k L.M)
    (l : ∀ (ω : offsets k m) t, ∀ s ∈ (tors k : Set (M k)) ∪ poles k, ∀ x,
      (x ∈ lo (along ω t s) → (fun i => f (x i)) ∈ lo' (along ω t s)) ∧ (x ∈ hi (along ω t s) → (fun i => f (x i)) ∈ hi' (along ω t s)))
    (e : ∀ y ∈ N', ∃ x ∈ N, ∀ i, y i = f (x i)) : Rows ⟨lo', hi', twist⟩ i n ξ N' := fun b ω => (h b ω).imp fun Q h => ⟨h.1, fun _ mem => by
  obtain ⟨y, mem', rfl⟩ := mem_part.1 mem
  obtain ⟨x, mem, e⟩ := e y mem'
  obtain ⟨v, ⟨g, vec, hi, lo, val⟩, eq⟩ := h.2 _ (mem_part.2 ⟨x, mem, rfl⟩)
  refine ⟨fun s i => f (v s i), ⟨fun s i => f (g s i), ?_, fun q p => (l ω _ q (.inr p) _).2 (hi q p), fun q p => (l ω _ q (.inr (h.1 p)) _).1 (lo q p),
    fun s p => by simpa only [Pi.sub_def, map_sub] using (l ω _ s (.inl p) _).1 (val s p)⟩, fun a s r => ?_⟩
  · refine (Submodule.span_le (p := (LineBundle.vec _ _).comap ((f.compLeft ι).compLeft (M k)))).2 ?_ vec
    rintro _ ⟨g, s, v, rfl⟩
    exact Submodule.subset_span ⟨g, s, fun i => f (v i), funext₂ fun _ _ => map_smul f ..⟩
  · simpa only [Pi.sub_def, map_sub, e] using (l ω _ s (.inl (.of_nsmul (r.1 ▸ (knots k ℓ a.1).2) n.ne_zero)) _).1 (eq a s r)⟩

theorem Graded.rows [Ranked L] [CharZero k] [Uncountable k] {Y : ℕ → Torus k → L.Sub ι} {c} {r g : ℕ → ℝ} {δ : ℝ} {P} {Q : Herm (Fin 2)} {d : ℤ} (graded : Graded Y c (axis i) r g δ P)
    (h : Reach m n (knots k ℓ)) (q : ξ.HasMatrix Q) (deg : ∀ ω, (onLine ω (axis i) twist).deg = d) :
    ∃ X : ℕ → L.Sub ((Mesh k ℓ × offsets k m) × ι), Monotone X ∧ (∀ j, Fibres.Has ⟨Y 0, Y j, 1⟩ P (·.2) (X j) ∧ Fibres.Rows ⟨Y 0, Y j, twist⟩ i n ξ (X j)) ∧
      ℓ ^ 2 * (Nat.card (offsets k m) / n ^ 2 * (∑ j ∈ range c, r j * min (n ^ 2 * (2 * (Q i i).re) + d + g j : ℝ) (ℓ ^ 2 * n ^ 2) - δ)) ≤
        ∑ j ∈ range c, exc (X (j + 1)) (pi fun p => Y j p.2) := by
  let := Fintype.ofFinite (torsion k ℓ)
  have card : Fintype.card (torsion k ℓ) = ℓ ^ 2 := by rw [Fintype.card_eq_nat_card, card_torsion]
  obtain ⟨R, _, ρ, count, onto, e⟩ := h.exists_lines (axis_one i)
  obtain ⟨e, fst, snd⟩ := e id
  choose N mono v large using fun (b : torsion k ℓ) r =>
    graded (cover n (slice i b.1 ξ) * onLine (ρ r) (axis i) twist) (offset_mem (ρ r)) (h.injective (AddSubgroup.inclusion_injective _))
  refine ⟨fun j => glue (Fibres.stack k m ℓ i) fun b => glue e (N b · j), fun _ _ l => glue_mono _ fun b => glue_mono _ fun r => mono b r l,
    fun j => ⟨Fibres.has_glue (q := fun _ p => p.2.1) (fun _ _ => rfl) fun b => Fibres.has_glue snd fun r => (v b r j).1,
      Fibres.rows_glue fun b => Fibres.pushed_glue h onto fst snd fun r => by simpa only [Fibres.Valued, MonoidHom.map_one, mul_one] using (v b r j).2⟩, ?_⟩
  have eq (j : ℕ) : (pi fun p : Mesh k ℓ × offsets k m => Y j p.2) = glue (Fibres.stack k m ℓ i) fun _ => glue e fun r => pi fun a => Y j (along (ρ r) (axis i) (h.lift a)) :=
    (Fibres.bot_eq_stack (W := ⟨Y j, Y j, 1⟩) i).trans (congrArg _ (funext fun _ => Fibres.bot_eq_glue (e := e) (p := fun p => p.2.1) snd))
  simp only [eq, excess_glue₂]
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun b _ => (Finset.sum_le_sum fun r _ => large b r).trans_eq Finset.sum_comm).trans_eq Finset.sum_comm)
  simp only [deg_mul, deg_cover, deg_slice q, deg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card, count, Nat.card_prod, card_torsion]
  push_cast; rfl

end GaussianFoundations.Points.Construction.Transport
