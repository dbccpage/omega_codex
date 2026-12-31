import Gln.GaussianModel.Ramanujan.Lattice.Families

noncomputable section

namespace RamanujanBound

open scoped MatrixGroups
open Pair

variable {F : Local} {k S : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n a b a' b' : ℕ} {A : Affine k F.p S} {T U : Set (Pair F k n)}
  {f g : Marked F k n → k} {m m' : Marked F k n}

structure Marked.Scales (m m' : Marked F k n) (u v : k) : Prop where
  pair : m'.pair = m.pair
  left : u ≠ 0
  right : v ≠ 0
  eq {T : Set (Pair F k n)} {a b : ℕ} {f : Marked F k n → k} : HasWeight T a b f → m.pair ∈ T → f m' = u ^ b / v ^ a * f m

theorem Marked.exists_scales (e : m'.pair = m.pair) : ∃ u v, m.Scales m' u v := by
  have key {L : F.WLat k n} {x y} (l : L ≤ m.pair.upper) (e : L.level = 0) (a : x ∈ m.pair.upper.sub) (b : x ∉ L.sub)
      (c : y ∈ m.pair.upper.sub) (d : y ∉ L.sub) : ∃ u : F.W k, u.res ≠ 0 ∧ y - u • x ∈ L.sub := by
    refine (Lat.exists_sub_smul l (by simp [e]) a b c).imp fun u h => ⟨fun z => ?_, h⟩
    obtain ⟨u, rfl⟩ := (Lat.residue_eq_zero (κ := k)).1 z
    rw [mul_smul] at h
    exact d ((L.sub.sub_mem_iff_left (Lat.scale_one_le.1 (Lat.scale_le_of_succ l (by simp [e])) _ (Submodule.smul_mem _ u a))).1 h)
  have h := e ▸ m'.marks
  obtain ⟨u, a, b⟩ := key m.pair.le (by simp) m.marks.1 m.marks.3 h.1 h.3
  obtain ⟨v, c, d⟩ := key m.pair.frob_le (by simp) m.marks.2 m.marks.4 h.2 h.4
  exact ⟨_, _, e, a, c, fun w t => w m m' u v t e b d⟩

theorem Marked.exists_rescale (m : Marked F k n) {t : k} (h : t ≠ 0) (pos : 0 < b) : ∃ m' u, m.Scales m' u 1 ∧ u ^ b = t := by
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t pos
  have z := ne_zero_pow pos.ne' h
  have i := z.isUnit.map (Witt.teich (algebraMap F.𝔽 k))
  let m' : Marked F k n := ⟨m.pair, _, m.y, Submodule.smul_mem _ _ m.marks.1, m.marks.2, mt (Submodule.smul_mem_iff_of_isUnit _ i).1 m.marks.3, m.marks.4⟩
  exact ⟨m', u, ⟨rfl, z, one_ne_zero, fun w t => by simpa using w m m' (.teich _ u) 1 t rfl (by simp [m']) (by simp [m'])⟩, rfl⟩

theorem Affine.RegVec.gl_smul {x : S → Fin n → F.UnramifiedCompletion k} (h : A.RegVec x) (g : GL (Fin n) (F.UnramifiedCompletion k)) : A.RegVec fun s => g • x s :=
  fun i => Affine.reg_sum (I := .univ) fun j => (Affine.reg_const (g i j)).mul (h j)

theorem Affine.Family.sub {m : S → Marked F k n} {T : Set S} (h : A.Family m) (c : A.Closed T) : c.sub.Family m :=
  have r {x : S → Fin n → F.UnramifiedCompletion k} (h : A.RegVec x) : c.sub.RegVec x := fun i => (h i).mono Set.inter_subset_left c.le_sub
  let ⟨ι, i, v, a, e⟩ := h.lower; ⟨⟨ι, i, v, fun j => r (a j), fun s p => e s p.1⟩, r h.x, r h.y⟩

theorem Affine.Family.smul {m : S → Marked F k n} (h : A.Family m) (γ : SL(n, F.K)) : A.Family fun s => γ • m s := by
  obtain ⟨ι, i, v, r, e⟩ := h.lower
  refine ⟨⟨ι, i, _, fun j => (r j).gl_smul (F.extendGL k γ.toGL), fun s p => ?_⟩, h.x.gl_smul _, h.y.gl_smul _⟩
  simp only [Marked.pair_smul, lower_smul, Lat.sub_smul, e s p]
  exact (Submodule.map_span ..).trans (congrArg _ (Set.range_comp ..).symm)

namespace Pair

def Closed (T : Set (Pair F k n)) : Prop := ∀ {S : Type} {A : Affine k F.p S} {z : S → Pair F k n}, A.Pairs z → A.Closed (z ⁻¹' T)

theorem closed_between (P Q : Lat F.O F.K n) : Closed {z : Pair F k n | z.Between P Q} := fun h => h.closed P Q

theorem Closed.union (c : Closed T) (d : Closed U) : Closed (T ∪ U) := fun h => (c h).union (d h)

theorem Closed.inter (c : Closed T) (d : Closed U) : Closed (T ∩ U) := fun h => (c h).inter (d h)

theorem closed_components (I : Set (Lat F.O F.K n)) : Closed {z : Pair F k n | ∃ B ∈ I, z.LiesOnComponent₂ B} := fun {_ _ z} h =>
  let ⟨J, j⟩ := h.finite
  (Affine.closed_biUnion (I := J) fun B _ => (Affine.closed_const (B ∈ I)).inter (h.closed (B.scale 1) B)).congr fun s p => by
    simp only [Set.mem_iUnion]; exact exists_congr fun B => ⟨fun h => h.2, fun h => ⟨j s p B h.2, h⟩⟩

theorem HasWeight.eq_zero (w : HasWeight T a b f) (t : m.pair ∈ T) (e : m'.pair = m.pair) : f m' = 0 ↔ f m = 0 := by
  obtain ⟨u, v, h⟩ := Marked.exists_scales e
  simp [h.eq w t, h.left, h.right]

theorem HasWeight.div_eq (w : HasWeight T a b f) (w' : HasWeight T a b g) (t : m.pair ∈ T) (e : m'.pair = m.pair) : f m' / g m' = f m / g m := by
  obtain ⟨u, v, h⟩ := Marked.exists_scales e
  rw [h.eq w t, h.eq w' t, mul_div_mul_left _ _ (by simp [h.left, h.right])]

namespace IsForm

theorem of_eq (h : IsForm T a b f) (e : a = a' := by ring) (e' : b = b' := by ring) : IsForm T a' b' f := e ▸ e' ▸ h

theorem mono (h : IsForm T a b f) (l : U ⊆ T) : IsForm U a b f := ⟨fun m m' u v t => h.1 m m' u v (l t), fun r t => h.2 r fun s p => l (t s p)⟩

theorem congr (h : IsForm T a b f) (e : ∀ m, m.pair ∈ T → f m = g m) : IsForm T a b g :=
  ⟨fun m m' u v t p => e m t ▸ e m' (p ▸ t) ▸ h.1 m m' u v t p, fun r t => Affine.congr _ (h.2 r t) fun s p => e _ (t s p)⟩

theorem zero : IsForm T a b 0 := ⟨by simp [HasWeight], fun _ _ => zero_mem _⟩

theorem const (c : k) : IsForm T 0 0 fun _ => c := ⟨by simp [HasWeight], fun _ _ => Affine.const _ c⟩

theorem add (h : IsForm T a b f) (h' : IsForm T a b g) : IsForm T a b (f + g) :=
  ⟨fun m m' u v t p x y => by simp [h.1 m m' u v t p x y, h'.1 m m' u v t p x y, mul_add], fun r t => add_mem (h.2 r t) (h'.2 r t)⟩

theorem mul (h : IsForm T a b f) (h' : IsForm T a' b' g) : IsForm T (a + a') (b + b') (f * g) :=
  ⟨fun m m' u v t p x y => by simp [h.1 m m' u v t p x y, h'.1 m m' u v t p x y]; ring, fun r t => mul_mem (h.2 r t) (h'.2 r t)⟩

theorem sum {ι : Type*} {I : Finset ι} {f : ι → Marked F k n → k} (h : ∀ i ∈ I, IsForm T a b (f i)) : IsForm T a b (∑ i ∈ I, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem prod {ι : Type*} {I : Finset ι} {f : ι → Marked F k n → k} {a b : ι → ℕ} (h : ∀ i, IsForm T (a i) (b i) (f i)) :
    IsForm T (∑ i ∈ I, a i) (∑ i ∈ I, b i) (∏ i ∈ I, f i) := by
  induction I using Finset.cons_induction with
  | empty => exact const 1
  | cons i I _ ih => simpa using (h i).mul ih

theorem pow (h : IsForm T a b f) (d : ℕ) : IsForm T (d * a) (d * b) (f ^ d) := by simpa using prod (I := .range d) fun _ => h

theorem smul (h : IsForm .univ a b f) (γ : SL(n, F.K)) : IsForm T a b fun m => f (γ • m) := by
  refine ⟨fun m m' u v _ p x y => h.1 _ _ u v trivial (by simpa) ?_ ?_, fun r _ => h.2 (r.smul γ) (by simp)⟩ <;>
    simpa only [Marked.pair_smul, Marked.x_smul, Marked.y_smul, lower_smul, Lat.frob_smul, Lat.mem_smul, smul_sub, smul_comm _ u, smul_comm _ v, inv_smul_smul]

theorem of_pow {e : ℕ} (h : IsForm T (F.p ^ e * a) (F.p ^ e * b) (f ^ F.p ^ e)) : IsForm T a b f :=
  have := F.charP_closed k
  ⟨fun m m' u v t p x y => iterateFrobenius_inj k F.p e ((h.1 m m' u v t p x y).trans (by simp only [iterateFrobenius_def, Pi.pow_apply]; ring)),
    fun r t => Affine.of_pow _ (e := e) (h.2 r t)⟩

theorem union (h : IsForm T a b f) (h' : IsForm U a b f) (c : Closed T) (d : Closed U) : IsForm (T ∪ U) a b f := by
  refine ⟨fun m m' u v t => t.elim (h.1 m m' u v) (h'.1 m m' u v), fun {S A m} r t => ?_⟩
  have key {T} (h : IsForm T a b f) (c : Closed T) : f ∘ m ∈ (c r.pairs).sub.ring := h.2 (r.sub _) fun _ => And.right
  exact Affine.of_closed (I := .univ) (T := fun i => cond i {s | (m s).pair ∈ U} {s | (m s).pair ∈ T})
    (Bool.forall_bool.2 ⟨fun _ => c r.pairs, fun _ => d r.pairs⟩) (by simpa using t) (Bool.forall_bool.2 ⟨fun _ => key h c, fun _ => key h' d⟩)

theorem of_components (h : ∀ B, IsForm {z | z.LiesOnComponent₂ B} a b f) : IsForm T a b f :=
  ⟨fun m m' u v _ => (h _).1 m m' u v m.pair.on_top, fun r _ => let ⟨I, i⟩ := r.pairs.finite
    Affine.of_closed (I := I) (fun B _ => r.pairs.closed (B.scale 1) B) (fun s p => ⟨_, i s p _ (on_top _), on_top _⟩)
      fun B _ => (h B).2 (r.sub (r.pairs.closed (B.scale 1) B)) fun _ => And.right⟩

theorem of_local (w : HasWeight T a b f)
    (h : ∀ m : Marked F k n, m.pair ∈ T → ∃ g a b a' b', g m ≠ 0 ∧ IsForm T a b g ∧ IsForm T a' b' (g * f)) : IsForm T a b f :=
  ⟨w, fun r t => Affine.of_local fun s p => let ⟨_, _, _, _, _, n, a, b⟩ := h _ (t s p); ⟨_, a.2 r t, b.2 r t, n⟩⟩

theorem div_mem (h : IsForm T a b f) (h' : IsForm T a b g) {m : S → Marked F k n} (r : A.Pairs fun s => (m s).pair)
    (t : ∀ s ∈ A.pts, (m s).pair ∈ T) (ne : ∀ s ∈ A.pts, g (m s) ≠ 0) : (fun s => f (m s) / g (m s)) ∈ A.ring := A.of_local fun s p => by
  obtain ⟨u, i, m', n, e, r⟩ := r.exists_family p
  have t' (s) (p : s ∈ (A.away i).pts) : (m' s).pair ∈ T := e s ▸ t s p.1
  obtain ⟨N, j⟩ := (A.away i).congr (g := fun s => f (m s) / g (m s))
    (mul_mem (h.2 r t') (Affine.inv_mem (h'.2 r t') fun s p => mt (h'.1.eq_zero (t s p.1) (e s)).1 (ne s p.1)))
    fun s p => (div_eq_mul_inv ..).symm.trans (h.1.div_eq h'.1 (t s p.1) (e s))
  exact ⟨_, pow_mem i N, j, pow_ne_zero _ n⟩

theorem closed_zeros (h : IsForm .univ a b f) {m : S → Marked F k n} (r : A.Pairs fun s => (m s).pair) : A.Closed {s | f (m s) = 0} := fun s p z => by
  obtain ⟨u, i, m', n, e, r⟩ := r.exists_family p
  obtain ⟨N, j⟩ := h.2 r (by simp)
  exact ⟨_, j, mul_ne_zero (pow_ne_zero _ n) (mt (h.1.eq_zero trivial (e s)).1 z), fun s _ z => mul_eq_zero_of_right _ ((h.1.eq_zero trivial (e s)).2 z)⟩

end IsForm

end Pair

end RamanujanBound
