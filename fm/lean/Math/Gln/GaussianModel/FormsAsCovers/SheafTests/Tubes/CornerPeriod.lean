import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.FixedChain

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory
open Matrix hiding vec diag
open NumberField
variable {n : ℕ} {c : Chain n} {r r' ρ t z z' : ℝ} {x y : Fin n → 𝔸} {g h : GL (Fin n) 𝔸}

theorem time_lt (s : c.z = 0) (R : c.Atomic r) (R' : c.Atomic r') : c.time 1 r < c.time 1 r' ↔ r < r' := ((c.beginsSharp s).timed 1).mono.lt_iff_lt R R'

theorem continuousAt_time (s : c.z = 0) (R : c.Atomic r) : ContinuousAt (c.time 1) r := ((c.beginsSharp s).timed 1).continuousAt R

namespace Stays
variable (s : Stays c)
include s

theorem time_le_stop (R : c.mirror.Atomic ρ) (e : c.mirror.time 1 ρ = start c.mirror) (R' : c.Atomic (-ρ)) : c.time 1 (-ρ) ≤ stop c := by
  by_contra! l
  obtain ⟨r, R₁, o⟩ := c.exists_time (c.isLowerSet_times 1 l.le (R'.time_mem 1))
  have k : ρ < -r := lt_neg.1 ((time_lt s.sharp R₁ R').1 (o ▸ l))
  obtain ⟨a, i, A, j, p⟩ := (R.eventually.and ((eventually_lt_nhds k).and ((continuousAt_time s.mirror.sharp R).eventually_lt_const (e ▸ s.mirror.start_lt)))).exists_gt
  have q := e ▸ (time_lt s.mirror.sharp R A).2 i
  obtain ⟨A', -, f⟩ := s.mirror.flip_time A ⟨q, p⟩
  rw [mirror_mirror] at A' f
  linarith [(time_lt s.sharp R₁ A').2 (lt_neg.1 j)]

theorem start_lt_time (R : c.Atomic r) (l : c.time 1 r < stop c) (R' : c.mirror.Atomic (-r)) : start c.mirror < c.mirror.time 1 (-r) := by
  obtain ⟨t, i, j⟩ := exists_between (max_lt l s.start_lt)
  obtain ⟨a, A, rfl⟩ := c.exists_time (s.mem_times j)
  obtain ⟨A', f, -⟩ := s.flip_time A ⟨(max_lt_iff.1 i).2, j⟩
  linarith [(time_lt s.mirror.sharp A' R').2 (neg_lt_neg ((time_lt s.sharp R A).1 (max_lt_iff.1 i).1))]

theorem orthogonal_stop (T : stop c ∈ c.times 1) (l : t < start c.mirror) (m : x ∈ c.group 1 (stop c)) (k : y ∈ c.mirror.group 1 t) : psi (y ⬝ᵥ x) = 1 := by
  obtain ⟨r, R, e⟩ := c.exists_time T
  obtain ⟨a, A, rfl⟩ := c.mirror.exists_time (s.mirror.mem_times (l.trans s.mirror.start_lt))
  rw [← e, R.group_time 1] at m
  refine Tube.orthogonal (lt_of_not_ge fun o => ?_) m (A.group_time 1 ▸ k)
  obtain ⟨b, i, B, j⟩ := (A.eventually.and ((continuousAt_time s.mirror.sharp A).eventually_lt_const l)).exists_gt
  have p : -b < r := by linarith
  have := s.start_lt_time (R.mono p.le) (e ▸ (time_lt s.sharp (R.mono p.le) R).2 p)
  rw [neg_neg] at this
  exact (this B).not_gt j

theorem atomic_mirror (R : c.Atomic r) (l : start c < c.time 1 r) : c.mirror.Atomic (-r) := by
  obtain ⟨a, i, e⟩ := (c.mem_fullTimes 1).1 (s.full (R.time_mem 1) l)
  exact ((c.beginsSharp s.sharp).timed 1).mono.injOn i.1 R e ▸ i.mirror.1.1

end Stays

theorem Fixes.inside_mirror (p : Fixes c g z z') (m : Match (g⁻¹ • c) r c r') (l : ρ < r)
    (k : ∀ y, finite y ∈ lattice (Fin n) 1 → ∃ x ∈ c.fwd.stab ρ, y - x ∈ win g) : Inside (c.mirror.fwd.stab (-r')) (dualGL g⁻¹) := fun ξ i o w => by
  obtain ⟨η, rfl⟩ : ∃ η, (dualGL g⁻¹).1 *ᵥ η = ξ := ⟨_, mulVec_inv ..⟩
  refine mulVec_mem_adelicLattice_iff.2 (inv_one (G := ℚ) ▸ (mem_lattice_inv one_ne_zero).2 fun y j => ?_)
  obtain ⟨x, a, b⟩ := k (vec 0 y) j
  have e := psi_integral w (mem_window_iff_mem_lattice.1 b)
  rw [o, val_dualGL, inv_inv, mulVec_transpose, ← dotProduct_mulVec, mulVec_inv, dotProduct_sub, AddChar.map_sub_eq_div,
    orthogonal (neg_lt_neg l) a ((p.next_mirror m).mem.2 i), psi_dotProduct] at e
  simpa using e

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {a : 𝓞 (Fld n)} {b : (Fld n)ˣ} {j : Fin (frank n)} {v : Fin (frank n) → 𝓞 (Fld n)}

theorem block_eq_zero : v j = 0 ↔ ∀ α, (coords n).vec v (restrictionIndexEquiv n (j, α)) = 0 := by
  simp only [Coords.vec_restrictionIndexEquiv]; exact (coords n).basis.forall_coord_eq_zero_iff.symm

theorem real_block (i : IsInt g (toInt (coords n).vec (a • 1))) (o : ∀ α, real x (restrictionIndexEquiv n (j, α)) = 0) (α) : real (g.1 *ᵥ x) (restrictionIndexEquiv n (j, α)) = 0 := by
  rw [real_apply, i, mulVec, dotProduct, Prod.fst_sum]
  refine Finset.sum_eq_zero ((restrictionIndexEquiv n).surjective.forall.2 fun (l, β) _ => ?_)
  obtain rfl | z := eq_or_ne j l
  · exact mul_eq_zero_of_right _ (o β)
  obtain ⟨v, e⟩ := (coords n).vec.surjective (Pi.single (restrictionIndexEquiv n (l, β)) 1)
  have := (block_eq_zero (v := a • v)).1 (smul_eq_zero_of_right a (block_eq_zero.2 (by simp [e, z]) : v j = 0)) α
  rw [← scalar_mulVec, e, mulVec_single_one, col_apply] at this
  simp [this]

namespace Acts
variable (k : Acts c (coords n).vec) (s : Stays c) (i : IsInt g (toInt (coords n).vec (a • 1))) (p : Prime a) (m : Match (g⁻¹ • c) r c r') (R : c.Atomic r)
  (old : ∀ l ≠ j, Pi.single l 1 ∈ k.vectors (R.time_mem 1))
include s i p m old

theorem next_lt (k' : Acts c.mirror (coords n).covec) (old' : ∀ l ≠ j, 0 < right c l) (lt : c.time 1 r < start c) : c.time 1 r' < stop c := by
  by_contra! le
  have R' := m.atomic'.2 R
  have T := c.isLowerSet_times 1 le (R'.time_mem 1)
  have back {x} (a : x ∈ c.group 1 (stop c)) (w : finite x ∈ lattice (Fin n) 1) : real (g.1 *ᵥ x) ∈ points c (c.time 1 r) :=
    ⟨_, by rw [R.group_time 1, ← m.mem, ← R'.group_time 1]; exact c.group_mono 1 le a, rfl, i.mem w⟩
  have all := s.grid_le_iff.2 s.start_lt.le
  obtain ⟨u, mu, nu⟩ := SetLike.not_le_iff_exists.1 fun l => (s.lt_stop T l).false
  have int {l} (o : l ≠ j) (α) : ∃ m : ℤ, m = u (restrictionIndexEquiv n (l, α)) := by
    obtain ⟨t, lt, m⟩ := (s.mirror.eventually_mem (old' l o)).exists_lt
    obtain ⟨y, a, e, w⟩ := (k'.vectors (s.mirror.mem_times (lt.trans s.mirror.start_lt))).smul_mem ((coords n).cobasis α) m
    obtain ⟨x, a', rfl, w'⟩ := mu
    have f : (coords n).covec ((coords n).cobasis α • Pi.single l 1) = Pi.single (restrictionIndexEquiv n (l, α)) 1 := funext <| (restrictionIndexEquiv n).surjective.forall.2 fun (l', β) => by
      by_cases o : l' = l <;> simp [Coords.covec_restrictionIndexEquiv, Pi.single_apply, Finsupp.single_apply, o, eq_comm (a := α)]
    have := s.orthogonal_stop T lt a' a
    rw [psi_integral w w', e, f, real_inner_comm, inner_ι, fourierChar_eq_one] at this
    simpa [Pi.single_apply] using this
  obtain ⟨x, mx, rx, w⟩ := sub_mem mu (all (ι_mem fun i => ⌊u i⌋))
  obtain ⟨v, e⟩ := (coords n).vec.surjective.exists.1 (s.points_le (lt.trans s.start_lt) (back mx w))
  have mv : v ∈ k.vectors (R.time_mem 1) := show _ ∈ points c _ from e ▸ back mx w
  have ev : v = v j • Pi.single j 1 := funext fun l => by
    obtain rfl | o := eq_or_ne l j
    · simp
    refine (block_eq_zero.2 fun α => ?_).trans (by simp [o])
    have := real_block (x := x) (j := l) i (fun α => by obtain ⟨m, e⟩ := int o α; simp [rx, ← e]) α
    simpa [← e] using this
  obtain ⟨α, β, one⟩ : IsCoprime a (v j) := p.irreducible.coprime_iff_not_dvd.2 fun ⟨d, o⟩ => nu <| by
    rw [ev, o, mul_smul, ← scalar_mulVec, eq_comm, i.real, rx, sub_eq_iff_eq_add] at e
    exact e ▸ add_mem (ι_mem _) (ι_mem _)
  have ma : a • Pi.single j 1 ∈ k.vectors (R.time_mem 1) := by
    obtain ⟨x, mx, rx, w⟩ := all (ι_mem ((coords n).vec (Pi.single j 1)))
    show _ ∈ points c _
    rw [← scalar_mulVec, ← i.real.2 rx]; exact back mx w
  refine lt.not_ge (k.start_le s (R.time_mem 1) fun l => (ne_or_eq l j).elim (old l) fun o => ?_)
  rw [ev] at mv
  simpa only [smul_smul, ← add_smul, one, one_smul, o] using add_mem (Submodule.smul_mem _ α ma) (Submodule.smul_mem _ β mv)

theorem onto (lt : c.time 1 r' < stop c) (no : ¬Inside (c.fwd.stab r) g) (y) (w : finite y ∈ lattice (Fin n) 1) : ∃ x ∈ c.fwd.stab r, y - x ∈ win g := by
  simp only [Inside, not_forall] at no
  obtain ⟨x₀, m₀, r₀, i₀, n₀⟩ := no
  let P := k.pairs (R.time_mem 1) i
  have mem {v : Fin (frank n) → 𝓞 (Fld n)} (d : ∀ l, a ∣ v l) : diag ((coords n).vec v) ∈ win g := by
    choose u e using d
    rw [show v = a • u from funext e, ← scalar_mulVec]; exact i.diag_mem _
  have rows (l) : ∃ w, (if l = j then 0 else Pi.single l 1, w) ∈ P ∧ (l = j → ¬∀ l, a ∣ w l) := by
    split_ifs with o
    · obtain ⟨v, w⟩ := (coords n).vec.surjective.exists.1 (i.dense i₀)
      exact ⟨v, ⟨x₀, by rwa [R.group_time 1], by simpa, w⟩, fun _ d => n₀ (by simpa using add_mem w (mem d))⟩
    · obtain ⟨x, m, r, w⟩ := old l o
      exact ((coords n).vec.surjective.exists.1 (i.dense w)).imp fun _ w => ⟨⟨x, m, r, w⟩, (absurd · o)⟩
  choose W hW nW using rows
  let q := Ideal.Quotient.mk (.span {a})
  have : Finite (_ ⧸ Ideal.span {a}) := Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using p.ne_zero)
  have onto := Finite.surjective_of_injective <| (injective_iff_map_eq_zero (vecMulLinear ((of W).map q))).2 fun u o => by
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left u
    have d (l) : a ∣ (∑ m, u m • W m) l := by
      rw [← Ideal.Quotient.eq_zero_iff_dvd]; simpa [vecMul, dotProduct] using congrFun o l
    obtain ⟨x, mx, rx, w⟩ := P.sum_mem (t := .univ) fun l _ => P.smul_mem (u l) (hW l)
    simp only [Prod.snd_sum, Prod.smul_snd] at w
    obtain ⟨v, e⟩ := (coords n).vec.surjective.exists.1 (m.kernel i R (s.points_le lt) (R.group_time 1 ▸ mx) rx (by simpa only [sub_add_cancel] using add_mem w (mem d)))
    rw [scalar_mulVec, (coords n).vec.injective.eq_iff, Prod.fst_sum] at e
    have d₁ {l} (o : l ≠ j) : a ∣ u l := ⟨v l, by
      refine .trans ?_ (congrFun e l).symm
      rw [Finset.sum_apply, Fintype.sum_eq_single l fun m z => by by_cases o : m = j <;> simp [o, z]]; simp [o]⟩
    refine funext fun l => (Ideal.Quotient.eq_zero_iff_dvd ..).2 ((ne_or_eq l j).elim d₁ fun o => o ▸ ?_)
    obtain ⟨l, z⟩ := not_forall.1 (nW j rfl)
    specialize d l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at d
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), dvd_add_left (Finset.dvd_sum fun m o => (d₁ (Finset.ne_of_mem_erase o)).mul_right _)] at d
    exact (p.dvd_or_dvd d).resolve_right z
  obtain ⟨v, w⟩ := (coords n).vec.surjective.exists.1 (i.dense w)
  obtain ⟨u, o⟩ := Ideal.Quotient.mk_surjective.comp_left.exists.1 (onto (q ∘ v))
  obtain ⟨x, mx, -, w'⟩ := P.sum_mem (t := .univ) fun l _ => P.smul_mem (u l) (hW l)
  have d := mem (v := v - ∑ m, u m • W m) fun l => by
    rw [← Ideal.Quotient.eq_zero_iff_dvd]; simpa [vecMul, dotProduct, sub_eq_zero] using (congrFun o l).symm
  simp only [Prod.snd_sum, Prod.smul_snd] at w'
  exact ⟨x, R.group_time 1 ▸ mx, by simpa using sub_mem (add_mem w d) w'⟩

end Acts

theorem Fixes.corner (f : Fixes c g z z') (k : Acts c (coords n).vec) (k' : Acts c.mirror (coords n).covec) (s : Stays c)
    (i : IsInt g (toInt (coords n).vec (a • 1))) (p : Prime a) (old : ∀ l ≠ j, 0 < left c l) (old' : ∀ l ≠ j, 0 < right c l) : min z z' ≤ duration c := by
  by_contra! short
  obtain ⟨l, l'⟩ := lt_min_iff.1 short
  rw [← s.duration_mirror] at l'
  unfold duration at l l'
  obtain ⟨ρ, R, e⟩ := c.exists_time s.start_mem.1
  have S : c.mirror.Atomic (-ρ) := by
    obtain ⟨ρ', m⟩ := f.exists_next R
    refine (f.next_mirror m).atomic'.2 (s.atomic_mirror (m.atomic'.2 R) (s.start_lt.trans_le (le_of_not_gt fun o => ?_)))
    linarith [f.time_next m R, (m.inside i R s e.ge o).hour i s.sharp R]
  have top := s.mirror.time_le_stop R e S
  have near : ∀ᶠ r in 𝓝 ρ, (∀ l ≠ j, ι ((coords n).vec (Pi.single l 1)) ∈ points c (c.time 1 r)) ∧ stop c - z < c.time 1 r :=
    (continuousAt_time s.sharp R).eventually (.and (eventually_all.2 fun l => eventually_all.2 fun o => e ▸ s.eventually_mem (old l o)) (eventually_gt_nhds (by linarith)))
  obtain ⟨r₁, l₁, o₁, t₁⟩ := near.exists_lt
  obtain ⟨r₂, l₂, ⟨⟨o₂, -⟩, S₂⟩, lt, t₂⟩ := ((near.and (continuousAt_neg.eventually S.eventually)).and ((eventually_gt_nhds l₁).and
    (((continuousAt_time s.mirror.sharp S).comp continuousAt_neg).eventually_lt_const (top.trans_lt (sub_lt_iff_lt_add.1 l'))))).exists_lt
  have R₁ := R.mono l₁.le
  have R₂ := R.mono l₂.le
  obtain ⟨r₁', m₁⟩ := f.exists_next R₁
  obtain ⟨r₂', m₂⟩ := f.exists_next R₂
  have n₁ := k.next_lt s i p m₁ R₁ o₁ k' old' (e ▸ (time_lt s.sharp R₁ R).2 l₁)
  have n₂ := k.next_lt s i p m₂ R₂ o₂ k' old' (e ▸ (time_lt s.sharp R₂ R).2 l₂)
  have inside := f.inside_mirror m₂ lt (k.onto s i p m₁ R₁ o₁ n₁ fun o => by linarith [f.time_next m₁ R₁, o.hour i s.sharp R₁])
  have S₂ := (f.next_mirror m₂).atomic'.1 S₂
  dsimp only [Function.comp] at t₂
  linarith [f.mirror.time_next (f.next_mirror m₂) S₂, inside.hour i.transpose s.mirror.sharp S₂, s.start_lt_time (m₂.atomic'.2 R₂) n₂ S₂]

theorem Stays.corner (s : Stays (view c h)) (f : c.IsFixed) (m : h ∈ linearGL n) (e : b.1 = a) (p : Prime a) {i} (l : ∀ j ≠ i, 0 < left (view c h) j)
    (r : ∀ j ≠ i, 0 < right (view c h) j) : min (c.fieldAnomaly b) (absDet h * c.fieldMirror.fieldAnomaly b) ≤ duration (view c h) :=
  (s.fixes_view f m e).corner (s.acts f m) (s.acts_mirror f m) s (isInt_mult e) p l r

end FormsAsCovers.Tube
