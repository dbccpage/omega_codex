import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.ConstantMaps
import Gln.GaussianModel.MaassForms.Variety.Hull.Map

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Hulls

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k F F' : SubField Ω} {X Y Z X' Y' : Sys Ω} {N A N' A' C Q Q' : Ω.Sub Unit} {ε δ e e' Λ : ℝ}
  {f : Ω.Map Unit Unit} {I : Type*}

namespace Including

def Goes (k : SubField Ω) (e : ℝ) (X Y : Sys Ω) : Prop := ∃ N A N' A', sys N A = X ∧ sys N' A' = Y ∧ Maps k e N A N' A'

theorem Maps.goes (h : Maps k e N A N' A') : Goes k e (sys N A) (sys N' A') := ⟨_, _, _, _, rfl, rfl, h⟩

namespace Goes

theorem mono (h : Goes k e X Y) (l : e ≤ e') : Goes k e' X Y := by obtain ⟨_, _, _, _, rfl, rfl, h⟩ := h; exact (h.mono l).goes

theorem trans (h : Goes k e X Y) (h' : Goes k e' Y Z) : Goes k (e + e') X Z := by
  obtain ⟨_, _, _, _, rfl, rfl, h⟩ := h
  obtain ⟨_, _, _, _, eq, rfl, h'⟩ := h'
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 eq
  simpa using (h.trans (h'.perm g)).goes

theorem mul_right (h : Goes k e X Y) (Z : Sys Ω) : Goes k (e * Z.rank) (X * Z) (Y * Z) := by
  obtain ⟨N, A, N', A', rfl, rfl, h⟩ := h
  obtain ⟨M, B, S, n, a, n', a', m, b, rfl⟩ := Z.exists_apart₄ N A N' A'
  rw [sys_mul n a m b, sys_mul n' a' m b, Sys.rank_sys]
  exact (h.times n a n' a' m b).goes

theorem mul_left (h : Goes k e X Y) (Z : Sys Ω) : Goes k (e * Z.rank) (Z * X) (Z * Y) := by simpa only [mul_comm Z] using h.mul_right Z

theorem rawHull_le_add_mul (h : Goes k e X Y) (x : k X.source) (p : 0 ≤ Λ) : X.raw k Λ ≤ Y.raw k Λ + Λ * e := by
  obtain ⟨N, A, N', A', rfl, rfl, f, c, l, d⟩ := h
  simp only [Sys.raw_sys_eq_unnormalisedHull, Sys.source_mem_sys] at x ⊢
  refine (unnormalisedHull_le_add_inf x p A (f.preimage A')).trans (add_le_add (le_rawHull fun K m => ?_) (mul_le_mul_of_nonneg_left ?_ p))
  · exact (rawHull_le p (Class.HasMap.preimage c m)).trans (add_le_add (excess_preimage_le₆ l K) (mul_le_mul_of_nonneg_left (f.excess_preimage_le₄ ..) p))
  · linarith [dist_inf_eq N A (f.preimage A'), exc_nonneg (N ⊓ A) (f.preimage A')]

theorem map {k' : SubField Ω'} (h : Goes k e X Y) (σ : PartialFieldEmb F Ω') (le : k ≤ F) (c : ∀ K : Ω.Sub (Unit ⊕ Unit), k K → k' (σ K))
    (x : X.Over k F) (y : Y.Over k F) : Goes k' e (X.map σ.toPPoint) (Y.map σ.toPPoint) := by
  obtain ⟨N, A, N', A', rfl, rfl, f, m, l, d⟩ := h
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 (x.mono le le_rfl)
  obtain ⟨n', a', -⟩ := Sys.over_sys.1 (y.mono le le_rfl)
  have g : F.HasMap f := le m
  rw [Sys.map_sys _ n a, Sys.map_sys _ n' a']
  simp only [PartialFieldEmb.toPPoint_apply]
  refine Maps.goes ⟨σ.onMap f, σ.graph_onMap g ▸ c _ m, σ.map_image g n ▸ σ.mono (g.image n) n' l, ?_⟩
  rwa [← σ.map_preimage g a', ← σ.map_inf n a, ← σ.map_inf n (g.preimage a'), σ.dist_eq (F.inf n a) (F.inf n (g.preimage a'))]

end Goes

theorem into_iff : Into k ε X Y ↔ ∃ Q Q' : Ω.Sub Unit, k Q ∧ k Q' ∧ Q ≠ ⊥ ∧ Q' ≠ ⊥ ∧ X.rank * rk Q = Y.rank * rk Q' ∧
    Goes k (ε * (X.rank * rk Q)) (X * sys Q ⊥) (Y * sys Q' ⊥) := by
  have r {N A Q : Ω.Sub Unit} {X} (e : sys N A = X * sys Q ⊥) : exc N A = X.rank * rk Q := by simpa using congr(($e).rank)
  constructor
  · rintro ⟨Q, Q', N, A, N', A', f, q, q', z, z', e, e', c, l, eq, d⟩
    exact ⟨Q, Q', q, q', z, z', by rw [← r e, ← r e', eq], N, A, N', A', e, e', f, c, l, r e ▸ d⟩
  · rintro ⟨Q, Q', q, q', z, z', eq, N, A, N', A', e, e', f, c, l, d⟩
    exact ⟨Q, Q', N, A, N', A', f, q, q', z, z', e, e', c, l, by rw [r e, r e', eq], r e ▸ d⟩

theorem Goes.into (h : Goes k e X Y) (eq : X.rank = Y.rank) (l : e ≤ ε * X.rank) : Into k ε X Y :=
  have z : (⊤ : Ω.Sub Unit) ≠ ⊥ := Copying.rk_pos.1 (by simp)
  into_iff.2 ⟨⊤, ⊤, k.top, k.top, z, z, by rw [eq], by simpa [← Sys.one_def] using h.mono l⟩

end Including
open Including

theorem into_sys (c : k f.graph) (l : f.image N ≤ N') (e : exc N A = exc N' A') (d : dist (N ⊓ A) (N ⊓ f.preimage A') ≤ ε * exc N A) :
    Into k ε (sys N A) (sys N' A') := (Maps.goes ⟨f, c, l, d⟩).into (by simpa) (by simp)

theorem into_of_isSub (s : X.IsSub k Y) (e : Y.rank ≤ X.rank) : Into k 0 X Y := by
  refine Goes.into (e := 0) ?_ (s.rank_le.antisymm e) (by simp)
  obtain ⟨C, N, A, -, l, rfl, rfl⟩ := s
  exact (Maps.of_le l (by simp)).goes

theorem into_of_le (l : C ≤ N) (g : N ≤ C ⊔ A) : Into k 0 (sys C A) (sys N A) :=
  into_sys (f := 1) Class.HasMap.one (by simpa) (by rw [exc, exc, show C ⊔ A = N ⊔ A by order]) (by simp)

theorem into_congr (e : N ⊓ A = N ⊓ A') : Into k 0 (sys N A) (sys N A') :=
  into_sys (f := 1) Class.HasMap.one (by simp) (by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, e]) (by simp [e])

namespace Into

theorem refl (k : SubField Ω) (X : Sys Ω) : Into k 0 X X := by obtain ⟨N, A, rfl⟩ := X.exists_rep; exact into_congr rfl

theorem mono (h : Into k ε X Y) (l : ε ≤ δ) : Into k δ X Y :=
  let ⟨Q, Q', q, q', z, z', e, h⟩ := into_iff.1 h
  into_iff.2 ⟨Q, Q', q, q', z, z', e, h.mono (mul_le_mul_of_nonneg_right l (mul_nonneg X.rank_nonneg (rk_nonneg Q)))⟩

theorem mono_const (h : Into k ε X Y) (l : k ≤ F) : Into F ε X Y :=
  let ⟨Q, Q', N, A, N', A', f, q, q', z, z', e, e', c, h⟩ := h; ⟨Q, Q', N, A, N', A', f, l q, l q', z, z', e, e', l c, h⟩

theorem rank_pos_iff (h : Into k ε X Y) : 0 < X.rank ↔ 0 < Y.rank := by
  obtain ⟨Q, Q', -, -, z, z', e, -⟩ := into_iff.1 h
  rw [← mul_pos_iff_of_pos_right (Copying.rk_pos.2 z), e, mul_pos_iff_of_pos_right (Copying.rk_pos.2 z')]

theorem nonneg (h : Into k ε X Y) (p : 0 < X.rank) : 0 ≤ ε := by
  obtain ⟨Q, Q', -, -, z, -, -, _, _, _, _, -, -, h⟩ := into_iff.1 h
  exact nonneg_of_mul_nonneg_left h.nonneg (mul_pos p (Copying.rk_pos.2 z))

theorem mul_right (h : Into k ε X Y) (Z : Sys Ω) : Into k ε (X * Z) (Y * Z) := by
  obtain ⟨Q, Q', q, q', z, z', e, h⟩ := into_iff.1 h
  refine into_iff.2 ⟨Q, Q', q, q', z, z', by simp only [Sys.rank_mul]; linear_combination Z.rank * e, ?_⟩
  rw [mul_right_comm X, mul_right_comm Y, Sys.rank_mul]
  exact (h.mul_right Z).mono (by linarith)

theorem mul_left (h : Into k ε X Y) (Z : Sys Ω) : Into k ε (Z * X) (Z * Y) := by simpa only [mul_comm Z] using h.mul_right Z

theorem of_mul_const (h : Into k ε (X * sys Q ⊥) (Y * sys Q' ⊥)) (q : k Q) (z : Q ≠ ⊥) (q' : k Q') (z' : Q' ≠ ⊥) : Into k ε X Y := by
  obtain ⟨R, R', N, A, N', A', f, r, r', n, n', e, e', h⟩ := h
  obtain ⟨M, m, p, eq⟩ := Sys.exists_const_mul q z r n
  obtain ⟨M', m', p', eq'⟩ := Sys.exists_const_mul q' z' r' n'
  exact ⟨M, M', N, A, N', A', f, m, m', p, p', by rw [e, mul_assoc, eq], by rw [e', mul_assoc, eq'], h⟩

theorem trans (h : Into k ε X Y) (h' : Into k δ Y Z) : Into k (ε + δ) X Z := by
  obtain ⟨Q, Q', q, q', z, z', e, h⟩ := into_iff.1 h
  obtain ⟨R, R', r, r', n, n', e', h'⟩ := into_iff.1 h'
  refine of_mul_const (of_mul_const (((h.mul_right (sys R ⊥)).trans (mul_right_comm Y _ _ ▸ h'.mul_right (sys Q' ⊥))).into ?_ (le_of_eq ?_))
    r n q' z') q z r' n' <;> simp only [Sys.rank_mul, Sys.rank_sys, excess_bot₂]
  · linear_combination rk R * e + rk Q' * e'
  · linear_combination -δ * rk R * e

theorem mul (h : Into k ε X Y) (h' : Into k δ X' Y') : Into k (ε + δ) (X * X') (Y * Y') := (h.mul_right X').trans (h'.mul_left Y)

theorem prod {s : Finset I} {ε : I → ℝ} {X Y : I → Sys Ω} (h : ∀ i ∈ s, Into k (ε i) (X i) (Y i)) :
    Into k (∑ i ∈ s, ε i) (∏ i ∈ s, X i) (∏ i ∈ s, Y i) := by
  induction s using Finset.cons_induction with
  | empty => exact refl k 1
  | cons i s _ ih => simpa using (h i (by simp)).mul (ih fun j m => h j (by simp [m]))

theorem pow (h : Into k ε X Y) (m : ℕ) : Into k (m * ε) (X ^ m) (Y ^ m) := by simpa using prod (s := .range m) fun _ _ => h

theorem map {k' : SubField Ω'} (h : Into k ε X Y) (σ : PartialFieldEmb F Ω') (le : k ≤ F) (c : ∀ {ι : Type} [Finite ι] {K : Ω.Sub ι}, k K → k' (σ K))
    (x : X.Over k F) (y : Y.Over k F) : Into k' ε (X.map σ.toPPoint) (Y.map σ.toPPoint) := by
  obtain ⟨Q, Q', q, q', z, z', e, h⟩ := into_iff.1 h
  have t {X : Sys Ω} {Q} (x : X.Over k F) (q : k Q) (z : Q ≠ ⊥) : σ Q ≠ ⊥ ∧ (X.map σ.toPPoint).rank * rk (σ Q) = X.rank * rk Q ∧
      X.map σ.toPPoint * sys (σ Q) ⊥ = (X * sys Q ⊥).map σ.toPPoint := by
    rw [← Copying.rk_pos, σ.rk_eq (le q), Sys.rank_map σ le x, Sys.map_mul _ le x (Sys.over_const q z), Sys.map_sys _ (le q) (Class.bot _)]
    simp [Copying.rk_pos, z]
  obtain ⟨n, a, b⟩ := t x q z
  obtain ⟨n', a', b'⟩ := t y q' z'
  refine into_iff.2 ⟨_, _, c q, c q', n, n', ?_⟩
  rw [a, a', b, b']
  exact ⟨e, h.map σ le (fun _ => c) (x.mul (Sys.over_const q z)) (y.mul (Sys.over_const q' z'))⟩

end Into

theorem into_mul_const_left (q : k Q) (z : Q ≠ ⊥) : Into k ε (X * sys Q ⊥) Y ↔ Into k ε X Y := by
  have t : (⊤ : Ω.Sub Unit) ≠ ⊥ := Copying.rk_pos.1 (by simp)
  exact ⟨fun h => .of_mul_const (by rwa [← Sys.one_def, mul_one]) q z k.top t,
    fun h => .of_mul_const (by rw [← Sys.one_def, mul_one]; exact h.mul_right _) k.top t q z⟩

theorem into_mul_const_right (q : k Q) (z : Q ≠ ⊥) : Into k ε X (Y * sys Q ⊥) ↔ Into k ε X Y :=
  (into_mul_const_left q z).symm.trans ⟨fun h => h.of_mul_const q z q z, fun h => h.mul_right _⟩

variable [Complete Ω]

theorem into_mul (r : k.Rich) (s : k.Swaps F) (X : Sys Ω) (y : Y.Over k F) : Into k 0 X (X * Y) := by
  suffices Into k 0 1 Y by simpa using this.mul_left X
  obtain ⟨N, A, rfl⟩ := Y.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 y
  obtain ⟨C, c, l, z, g, e⟩ := r.exists_compl_in (r.swaps_iff_le_exchangeable.1 s a) n
  rw [← into_mul_const_left c (Copying.rk_pos.1 (e ▸ p)), one_mul]
  simpa using (into_congr (k := k) (A := ⊥) (by rw [inf_comm C A, z, inf_bot_eq])).trans (into_of_le (A := A) l (by order))

theorem into_pow (r : k.Rich) (s : k.Swaps F) (x : X.Over k F) {m n : ℕ} (l : m ≤ n) : Into k 0 (X ^ m) (X ^ n) :=
  pow_mul_pow_sub X l ▸ into_mul r s _ (x.pow _)

theorem Into.covers (h : Into k ε X Y) (r : k.Rich) (x : X.Over k F) (y : Y.Over k F') : Sys.Covers k ε Y X := fun M m Λ l => by
  obtain ⟨Q, Q', q, q', z, z', e, h⟩ := into_iff.1 (h.mul_right M)
  have o := (x.top.mul m).mul (Sys.over_const q z)
  have a := h.rawHull_le_add_mul o.source l
  rw [o.raw_eq_rank_mul_hull, ((y.top.mul m).mul (Sys.over_const q' z')).raw_eq_rank_mul_hull, Sys.hull_mul_const r (x.top.mul m).source (Sys.over_const q z) l,
    Sys.hull_mul_const r (y.top.mul m).source (Sys.over_const q' z') l] at a
  simp only [Sys.rank_mul _ (sys _ _), Sys.rank_sys, excess_bot₂, ← e] at a
  exact le_of_mul_le_mul_left (by linarith) (mul_pos (x.top.mul m).pos (Copying.rk_pos.2 z))

end SteinbergRankThree
