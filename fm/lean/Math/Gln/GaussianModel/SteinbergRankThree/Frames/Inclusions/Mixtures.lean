import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Ranks
import Gln.GaussianModel.MaassForms.Variety.Hull.Mixture

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Hulls Including Finset

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Y : Sys Ω} {N A N' A' Q Q' : Ω.Sub Unit} {ε δ e e' : ℝ} {I : Type*} [Fintype I]

namespace Including

theorem sys_inf_of_indep (n : Indep N Q) (a : Indep A Q) : sys (N ⊓ Q) A = sys N A * sys Q ⊥ :=
  let ⟨S, n, q⟩ := n; let ⟨T, a, q'⟩ := a
  sys_inf (S := S ∪ T) (On.inl n) (On.inr a) (Set.compl_union .. ▸ On.inter q q')

theorem over_definedOver_of_rich_of_swaps (r : k.Rich) (s : k.Swaps F) (x : X.Over k F) : X.Over k (old k) := x.mono le_rfl (r.swaps_iff_le_exchangeable.1 s)

variable [Complete Ω]

theorem Goes.maps (h : Goes k e (sys N A) (sys N' A')) (r : k.Rich) (x : (sys N A).Over k (old k)) (y : (sys N' A').Over k (old k)) (l : e < e') :
    Maps k e' N A N' A' := by
  obtain ⟨M, B, M', B', eq, eq', h⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 eq
  obtain ⟨g', rfl, rfl⟩ := sys_eq_iff.1 eq'.symm
  have m := h.perm g
  rw [← perm_mul, ← perm_mul] at m
  simpa using m.trans (.of_perm r (Sys.over_sys.1 y).1 (Sys.over_sys.1 y).2.1 _ (sub_pos.2 l))

theorem maps_of_into (h : Into k ε (sys N A) (sys N' A')) (r : k.Rich) (x : (sys N A).Over k (old k)) (y : (sys N' A').Over k (old k))
    (eq : exc N A = exc N' A') (l : ε < δ) : Maps k (δ * exc N A) N A N' A' := by
  obtain ⟨Q, Q', q, q', z, z', e, h⟩ := into_iff.1 h
  have p := (Sys.over_sys.1 x).2.2
  simp only [Sys.rank_sys, ← eq, mul_right_inj' p.ne'] at e h
  have pos := Copying.rk_pos.2 z
  obtain ⟨m, small⟩ := exists_nat_one_div_lt pos
  obtain ⟨S, c, ⟨n, a⟩, n', a'⟩ := Site.exists_large (((eventually_on N).and (eventually_on A)).and ((eventually_on N').and (eventually_on A')))
  obtain ⟨E, rank, mem, off⟩ := r.packings.exists_uniform (Fin (m + 1)) c
  simp only [Fintype.card_fin, Nat.cast_succ, ← one_div] at rank
  obtain ⟨P, kp, -, rp⟩ := r.ample.exists_rk Set.countable_empty (by positivity) ((div_le_one pos).2 small.le)
  have zp : P ≠ ⊥ := Copying.rk_pos.1 (rp ▸ by positivity)
  rw [eq_div_iff pos.ne', mul_comm] at rp
  have iso {Q'} (q : k Q') (z : Q' ≠ ⊥) (e : rk Q = rk Q') (i) :
      Goes k 0 (sys (E i) ⊥) (sys Q' ⊥ * sys P ⊥) ∧ Goes k 0 (sys Q' ⊥ * sys P ⊥) (sys (E i) ⊥) := by
    obtain ⟨M, km, -, eq⟩ := Sys.exists_const_mul q z kp zp
    have t : rk (E i) = rk M := by simpa [rank, ← e, rp] using congr(($eq).rank)
    rw [eq]
    exact ⟨(Maps.const r (mem i) km t.ge).goes.mono (by simp [t]), (Maps.const r km (mem i) t.le).goes.mono (by simp [t])⟩
  have piece (i) : Maps k (rk (E i) * (δ * exc N A)) (N ⊓ E i) A (N' ⊓ E i) A' := by
    have g := h.mul_right (sys P ⊥)
    rw [mul_assoc (sys _ _), mul_assoc (sys _ _)] at g
    replace g := (((iso q z rfl i).1.mul_left _).trans g).trans ((iso q' z' e i).2.mul_left _)
    have t : 0 < rk (E i) := rank i ▸ by positivity
    have o := Sys.over_const (F := old k) (mem i) (Copying.rk_pos.1 t)
    replace x := x.mul o
    replace y := y.mul o
    simp only [← sys_inf n a (off i), ← sys_inf n' a' (off i), Sys.rank_sys, excess_bot₂] at g x y
    refine g.maps r x y ?_
    rw [rank, ← rp] at t ⊢
    linarith [mul_lt_mul_of_pos_right l (mul_pos t p)]
  simpa only [E.mix_const (off.off_compl n), E.mix_const (off.off_compl a), E.mix_const (off.off_compl n'), E.mix_const (off.off_compl a'),
    E.mean_const] using Maps.mix mem piece

theorem isMix_self (h : k.HasPackings) (X : Sys Ω) {p : I → ℝ} (z : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) : X.IsMix k p fun _ => X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨S, c, n, a⟩ := Sys.exists_sites N A
  obtain ⟨Q, e, q, o⟩ := h.exists_partition z one c
  exact ⟨Q, fun _ => N, fun _ => A, q, by rw [Q.mix_const (o.off_compl n), Q.mix_const (o.off_compl a)],
    fun i => ⟨o.off_compl n, o.off_compl a, rfl, by rw [e]⟩⟩

end Including

namespace Into
variable [Complete Ω]

theorem mix {p ε : I → ℝ} {X' Y' : I → Sys Ω} (r : k.Rich) (s : k.Swaps F) (m : X.IsMix k p X') (m' : Y.IsMix k p Y')
    (x : ∀ i, (X' i).Over k F) (y : ∀ i, (Y' i).Over k F) (h : ∀ i, Into k (ε i) (X' i) (Y' i)) (l : ∑ i, p i * ε i < δ) : Into k δ X Y := by
  have px := (m.over le_baseConstantPart fun i => over_definedOver_of_rich_of_swaps r s (x i)).pos
  wlog eq : X.rank = Y.rank generalizing X Y X' Y'
  · have py := (m'.over le_baseConstantPart fun i => over_definedOver_of_rich_of_swaps r s (y i)).pos
    obtain ⟨Q, q, -, e⟩ := r.ample.exists_rk Set.countable_empty py.le (Y.rank_le_size.trans Y.size_le_one)
    obtain ⟨Q', q', -, e'⟩ := r.ample.exists_rk Set.countable_empty px.le (X.rank_le_size.trans X.size_le_one)
    have z := Copying.rk_pos.1 (e ▸ py)
    have z' := Copying.rk_pos.1 (e' ▸ px)
    exact (this (m.mul_right _) (m'.mul_right _) (fun i => (x i).mul (Sys.over_const q z)) (fun i => (y i).mul (Sys.over_const q' z'))
      (fun i => (into_mul_const_left q z).2 ((into_mul_const_right q' z').2 (h i))) (by simp [e, px, py])
      (by simp [e, e', mul_comm])).of_mul_const q z q' z'
  have one := m.sum_eq px
  obtain ⟨Q, N, A, q, e, m⟩ := m
  obtain ⟨Q', N', A', q', e', m'⟩ := m'
  refine Goes.into ⟨_, _, _, _, e, e', .mix (e := fun i => (ε i + (δ - ∑ i, p i * ε i)) * p i * X.rank) q fun i => ?_⟩ eq ?_
  · obtain ⟨n, a, e, t⟩ := m i
    obtain ⟨n', a', e', t'⟩ := m' i
    by_cases z : Q i = ⊥
    · exact Maps.zero.mono (by simp [mul_assoc, ← t, z, rk_bot, exc])
    have z' : Q' i ≠ ⊥ := fun e => by simp [e, rk_bot, ← eq, ← t, z, (x i).pos.ne'] at t'
    replace e := e ▸ sys_inf_of_indep (n i) (a i)
    replace e' := e' ▸ sys_inf_of_indep (n' i) (a' i)
    have u : exc (N i ⊓ Q i) (A i) = p i * X.rank := by rw [← t, ← Sys.rank_sys, e]; simp [mul_comm]
    rw [mul_assoc, ← u]
    exact maps_of_into (by rw [e, e', into_mul_const_left (q i) z, into_mul_const_right (q' i) z']; exact h i) r
      (e ▸ (over_definedOver_of_rich_of_swaps r s (x i)).mul (Sys.over_const (q i) z)) (e' ▸ (over_definedOver_of_rich_of_swaps r s (y i)).mul (Sys.over_const (q' i) z'))
      (by rw [u, eq, ← t', ← Sys.rank_sys, e']; simp [mul_comm]) (by linarith)
  · rw [← sum_mul]
    simp [add_mul, sum_add_distrib, ← mul_sum, one, mul_comm (ε _)]

theorem mix_right {p ε : I → ℝ} {Y' : I → Sys Ω} (r : k.Rich) (s : k.Swaps F) (m : Y.IsMix k p Y')
    (x : X.Over k F) (y : ∀ i, (Y' i).Over k F) (h : ∀ i, Into k (ε i) X (Y' i)) (l : ∑ i, p i * ε i < δ) : Into k δ X Y :=
  have z := (m.over le_baseConstantPart fun i => over_definedOver_of_rich_of_swaps r s (y i)).pos
  mix r s (isMix_self r.packings X (m.nonneg z) (m.sum_eq z)) m (fun _ => x) y h l

theorem mix_left {p ε : I → ℝ} {X' : I → Sys Ω} (r : k.Rich) (s : k.Swaps F) (m : X.IsMix k p X')
    (x : ∀ i, (X' i).Over k F) (y : Y.Over k F) (h : ∀ i, Into k (ε i) (X' i) Y) (l : ∑ i, p i * ε i < δ) : Into k δ X Y :=
  have z := (m.over le_baseConstantPart fun i => over_definedOver_of_rich_of_swaps r s (x i)).pos
  mix r s m (isMix_self r.packings Y (m.nonneg z) (m.sum_eq z)) x (fun _ => y) h l

theorem exists_map (h : Into k ε (sys N A) (sys N' A')) (r : k.Rich) (s : k.Swaps F) (x : (sys N A).Over k F) (y : (sys N' A').Over k F)
    (e : exc N A = exc N' A') (l : ε < δ) {R : Set Site} (c : R.Countable) (o : On Rᶜ N ∧ On Rᶜ A ∧ On Rᶜ N' ∧ On Rᶜ A') :
    ∃ f : Ω.Map Unit Unit, k f.graph ∧ On Rᶜ f.graph ∧ f.image N ≤ N' ∧ dist (N ⊓ A) (N ⊓ f.preimage A') ≤ δ * exc N A :=
  let ⟨_, m, le, d⟩ := maps_of_into h r (over_definedOver_of_rich_of_swaps r s x) (over_definedOver_of_rich_of_swaps r s y) e l
  let ⟨f, m, off, le, _, eq⟩ := exists_move m le c o
  ⟨f, m, off, le, eq ▸ d⟩

theorem exists_onto (h : Into k ε (sys N A) (sys N' A')) (r : k.Rich) (s : k.Swaps F) (x : (sys N A).Over k F) (y : (sys N' A').Over k F)
    (e : exc N A = exc N' A') (l : 2 * ε < δ) {R : Set Site} (c : R.Countable) (o : On Rᶜ N ∧ On Rᶜ A ∧ On Rᶜ N' ∧ On Rᶜ A') :
    ∃ f : Ω.Map Unit Unit, k f.graph ∧ On Rᶜ f.graph ∧ f.image N ≤ N' ∧ N' ≤ f.image N ⊔ A' ∧ exc N (f.preimage A') = exc N A ∧
      dist (N ⊓ A) (N ⊓ f.preimage A') ≤ δ * exc N A := by
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 (over_definedOver_of_rich_of_swaps r s y)
  obtain ⟨_, m, le, full, d⟩ := (maps_of_into (δ := δ / 2) h r (over_definedOver_of_rich_of_swaps r s x) (over_definedOver_of_rich_of_swaps r s y) e (by linarith)).exists_onto r
    (Sys.over_sys.1 x).1 n a e
  obtain ⟨f, m, off, le, same, eq⟩ := exists_move m le c o
  exact ⟨f, m, off, le, by rw [← excess_eq_zero₂, sup_comm, exc_sup_eq_sub_of_le le, excess_image_eq_excess_preimage₄]; linarith, same.trans full, by linarith⟩

theorem exists_spectators (h : Into k ε (sys N A) (sys N' A')) (r : k.Rich) (s : k.Swaps F) (x : (sys N A).Over k F) (y : (sys N' A').Over k F)
    (l : 2 * ε < δ) {R S : Set Site} (c : R.Countable) (c' : S.Countable) (d : Disjoint R S) (o : On S N ∧ On S A ∧ On S N' ∧ On S A') :
    ∃ (Q Q' : Ω.Sub Unit) (f : Ω.Map Unit Unit), k Q ∧ k Q' ∧ Q ≠ ⊥ ∧ Q' ≠ ⊥ ∧ On (R ∪ S)ᶜ Q ∧ On (R ∪ S)ᶜ Q' ∧ exc N A * rk Q = exc N' A' * rk Q' ∧
      k f.graph ∧ On Rᶜ f.graph ∧ f.image (N ⊓ Q) ≤ N' ⊓ Q' ∧ N' ⊓ Q' ≤ f.image (N ⊓ Q) ⊔ A' ∧ exc (N ⊓ Q) (f.preimage A') = exc N A * rk Q ∧
      dist (N ⊓ Q ⊓ A) (N ⊓ Q ⊓ f.preimage A') ≤ δ * (exc N A * rk Q) := by
  obtain ⟨n, a, n', a'⟩ := o
  obtain ⟨Q, q, o, e⟩ := r.ample.exists_rk (c.union c') (exc_nonneg N' A') ((excess_le_rk₂ ..).trans (rk_le_one _))
  obtain ⟨Q', q', o', e'⟩ := r.ample.exists_rk (c.union c') (exc_nonneg N A) ((excess_le_rk₂ ..).trans (rk_le_one _))
  have z := Copying.rk_pos.1 (e ▸ (Sys.over_sys.1 y).2.2)
  have z' := Copying.rk_pos.1 (e' ▸ (Sys.over_sys.1 x).2.2)
  have u : On Sᶜ Q := by sites
  have u' : On Sᶜ Q' := by sites
  have eq : exc N A * rk Q = exc N' A' * rk Q' := by rw [e, e', mul_comm]
  replace x := x.mul (Sys.over_const q z)
  replace y := y.mul (Sys.over_const q' z')
  rw [← into_mul_const_left q z, ← into_mul_const_right q' z'] at h
  simp only [← sys_inf n a u, ← sys_inf n' a' u'] at h x y
  obtain ⟨f, t⟩ := h.exists_onto r s x y (by rwa [excess_inf_eq_mul_rk₂ n a u, excess_inf_eq_mul_rk₂ n' a' u']) l c (by and_intros <;> sites)
  exact ⟨Q, Q', f, q, q', z, z', o, o', eq, excess_inf_eq_mul_rk₂ n a u ▸ t⟩

end Into
end SteinbergRankThree
