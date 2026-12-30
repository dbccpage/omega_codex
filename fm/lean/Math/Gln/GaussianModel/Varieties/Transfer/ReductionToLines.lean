import Gln.GaussianModel.Varieties.Transfer.UnitMultiples
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Transfer
open Filter Topology Contract GaussianCohomology RamanujanBound
open GaussianFoundations.Laurent (OpField)
open Jets (rlen)
open Fintype (card)
attribute [local irreducible] mrank rdim Problem.sol Germs.dim
variable {A F R J α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Fintype J] [Fintype α] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]
  {S T : Blocks} {C : Factor} {γ : Germs F R}

theorem Rational.of_away (D : ℤ) [IsLocalization.Away D A] : Rational A := ⟨(IsLocalization.injective_iff_map_algebraMap_eq (.powers D) _).2 fun _ _ =>
  ⟨congrArg _, fun h => congrArg _ (by simpa using h)⟩, fun a => (IsLocalization.surj (.powers D) a).elim fun x h => ⟨x.1 / x.2.1, by
    rw [Rat.cast_div, eq_div_iff (by simpa using (IsLocalization.map_units A x.2).map (algebraMap A Qbar))]; simpa using congrArg (algebraMap A Qbar) h⟩⟩

variable (A S C) in
structure Suits : Prop where
  good : ∀ X ∈ insert C (Set.range S.factor), GoodOver A X
  cancels : ∀ T ∈ ({S, C.blocks false} : Set Blocks), ∀ (X : Variety A) [Embedded X T] [Jets.Base X], Cancels X

variable (S C) in
theorem exists_suits : ∃ D : ℕ, D ≠ 0 ∧ ∀ (A : Type) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Rational A], IsUnit (D : A) → Suits A S C := by
  choose D ne good using exists_good
  choose D' ne' cancels using exists_cancels
  refine ⟨D C * (∏ k, D (S.factor k)) * (D' S * D' (C.blocks false)).natAbs, by simp [ne, ne', Finset.prod_eq_zero_iff], fun A _ _ _ _ _ u => ?_⟩
  simp only [Nat.cast_mul, Nat.cast_prod, IsUnit.mul_iff, IsUnit.prod_univ_iff] at u
  have u' := isUnit_of_dvd_unit (Int.cast_dvd_cast (α := A) _ _ Int.dvd_natAbs_self) ((Int.cast_natCast (R := A) _).symm ▸ u.2)
  rw [Int.cast_mul, IsUnit.mul_iff] at u'
  refine ⟨fun X m 𝒪 K _ _ _ _ _ _ => good X 𝒪 K (map_natCast (algebraMap A 𝒪) _ ▸ IsUnit.map _ ?_), fun T m => cancels T A ?_⟩
  · obtain rfl | ⟨k, rfl⟩ := m; exacts [u.1.1, u.1.2 k]
  · obtain rfl | rfl := m; exacts [u'.1, u'.2]

variable [Rational A] (X : Variety A) [e : Embedded X S] [Jets.Base X]

section
variable {G : Local A} {Λ : Type} [Ring Λ] (L : Layout S G) (Q : G.Value Λ)

def solLen [BigLength Λ] (mark : S.Mark → Submodule Λ Q) (W : Problem S G.Coef α) (top : Submodule Λ Q) : ℝ := rlen Λ (Q.sol mark W top)

theorem top_eq (N) (b : ℕ) : L.top X Q N b = topAt X L Q N fun _ => b := by simp only [Layout.top, topAt, ← Nat.cast_mul, Int.ceil_natCast]

theorem axis_eq (j) : L.axis X Q j = times X L Q fun v => if j v.1 = v.2 then 1 else 0 := by simp only [Layout.axis, times, monomial_eq_mono]

theorem exponents_single (j) : S.exponents (Pi.single j 1) = fun v => if S.axis j v.1 = v.2 then 1 else 0 :=
  funext fun _ => (Fintype.sum_eq_single j (by simp +contextual)).trans (by simp)

theorem turn_cycleMarks (m : J → S.Mark) (σ j) : (cycleMarks α m j).turn σ = cycleMarks α (fun j => (m j).turn σ) j := funext fun k => by
  rcases j with ⟨_, _ | ⟨_ | k', _⟩⟩
  · simp [cycleMarks, Blocks.Mark.turn, Blocks.Mark.shift]
  · simp [cycleMarks, Blocks.Mark.turn, Blocks.Mark.zero]
  · obtain rfl | e := eq_or_ne k k' <;> simp [cycleMarks, Blocks.Mark.turn, Blocks.Mark.zero, Blocks.Mark.divisor, *]

theorem isUnitLayout_at_each_place_iff {v : Place A} {side} {L : Layout S v.toLocal} (h : v.IsUnitLayout side L) (k) :
    (∀ i, L.u i k = S.units (unitOn v (side k) i) k) ∧ L.conj k = if S.moving k then conjOn v (side k) else .id _ := by
  have := h.moving k
  by_cases a : side k <;> simp_all [h.u, h.conj, Place.scale, Blocks.units, unitOn, conjOn]
end

namespace ShallowLines
variable {l : Ultrafilter ℕ} {v : ℕ → Place A} {lifts : Subalgebra Qbar (F × ∀ t, (v t).Coef)} (h : ShallowLines γ l v lifts) (steady : Steady)
include h

theorem sight {I : Type} {l' : Ultrafilter I} {ι : I → ℕ} (le : Tendsto ι l' l) {Λ : I → Type} [∀ t, Ring (Λ t)] [∀ t, BigLength (Λ t)] {Q : ∀ t, (v (ι t)).Value (Λ t)} {N}
    (V : Sight l' Q N) (fine : ∀ t, (Q t).Fine (v (ι t)).π (N t)) (pos : ∀ t, 0 < rlen (Λ t) (N t)) : ∃ φ : lifts →+* V.carrier,
      V.Generic γ φ ((AlgHom.fst ..).comp lifts.val) (fun k t => unitOn (v (ι t)) k) (fun k t => conjOn (v (ι t)) k) ∧ ∀ x, V.ψ (fun t => coef (x.1.2 (ι t))) = φ x := by
  refine ⟨V.ψ.comp (.pi fun t => (coef.comp ((Pi.evalAlgHom _ _ (ι t)).comp ((AlgHom.snd ..).comp lifts.val))).toRingHom), ⟨fun _ => rfl, fun k t => tendsto_atTop.2 fun n =>
    ((v _).dvd _ n.succ_pos).mono fun i h => (n.le_succ.trans (Nat.le_of_dvd ((v _).pos i) h)).trans (Nat.le_mul_of_pos_left _ (by split_ifs <;> simp)),
    fun side 𝔣 has b hb nat => (h side hb nat).elim fun P k => ⟨(P <| ι ·), fun M int => ?_⟩⟩, fun _ => rfl⟩
  refine Eq.trans (congrArg _ (Matrix.ext fun p q => ?_)) (tendsto_nhds_unique (V.tendsto fun t => M.map (Sum.elim (fun s => (P _).jet (𝔣 t) (s.1, conjOn (v (ι t)) (side s.1) s.2.1, s.2.2))
    fun x => coef (x.1.2 (ι t)))) (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => (le.eventually (k M int ε hε)).mono fun t h => ?_))
  · simp only [Matrix.map_apply, Matrix.of_apply]; cases M p q <;> rfl
  rw [Metric.mem_closedBall, Real.dist_eq, div_sub' (pos t).ne', abs_div, abs_of_pos (pos t), div_le_iff₀ (pos t), mul_comm]
  exact h _ (has t).mem _ _ (fine t).kill (fine t).whole (fine t).fin.out

include steady

section
variable (good : ∀ k, GoodOver A (T.factor k)) {M : ∀ t {Λ : Type} [Ring Λ], (v t).Value Λ → (v t).Value Λ}
  {top : ∀ t {Λ : Type} [Ring Λ] (Q : (v t).Value Λ), Submodule Λ Q → (T.ι → ℕ) → Submodule Λ (M t Q)} {mark : ∀ t {Λ : Type} [Ring Λ] (Q : (v t).Value Λ), T.Mark → Submodule Λ (M t Q)}
  {U : ∀ t, (v t).I → T.ι → ℕ} {σ : ℕ → T.ι → Qbar →+* Qbar} (side : T.ι → Bool)
  (isUnitLayout_at_each_place : ∀ t k, (∀ i, U t i k = T.units (unitOn (v t) (side k) i) k) ∧ σ t k = if T.moving k then conjOn (v t) (side k) else .id _)
  (fam : ∀ {I : Type} (ι : I → ℕ) {Λ : I → Type} [∀ t, Ring (Λ t)] [∀ t, BigLength (Λ t)] {Q : ∀ t, (v (ι t)).Value (Λ t)} {N : ∀ _, _}, (∀ t, (Q t).Whole (N t)) →
    Family (fun t => M _ (Q t)) N (U <| ι ·) (σ <| ι ·) (fun t => top _ (Q t) (N t)) fun t => mark _ (Q t)) {W : Problem T lifts α} (fin : W.Finite) {d : T.ι → ℕ} (hd : ∀ k, 0 < d k)
include good isUnitLayout_at_each_place fam fin hd

theorem near (ε) (hε : 0 < ε) : ∀ᶠ t in l, (v t).Near ε (γ.dim (W.map (·.1.1)) (d ·)) fun Q N => solLen (M t Q) (mark t Q) (W.map (·.1.2 t)) (top t Q N d) := by
  obtain ⟨n, m, f, rfl⟩ := exists_range fin
  simp only [Problem.map_range]
  refine by_contra fun bad => ?_
  obtain ⟨s, mem, bad⟩ := eventually_iff_exists_mem.1 (Ultrafilter.eventually_not.2 bad)
  simp only [Place.Near, not_forall, not_le] at bad
  choose Λ _ _ Q N kill whole fin bad using fun t : s => bad t t.2
  have (t : s) : FinLen (Λ t) (N t) := ⟨fin t⟩
  have pos (t) : 0 < rlen (Λ t) (N t) := ENNReal.toReal_nonneg.lt_of_ne' fun (z : rlen .. = _) => (bad t).not_ge (by
    have ⟨_, e⟩ := (fam _ whole).finLen t d
    rw [z, mul_zero, mul_zero, sub_zero, solLen, abs_of_nonneg Jets.realLength_nonneg, Local.Value.sol]
    grw [realLength_mono inf_le_left, realLength_pi, e z]; simp)
  obtain ⟨V⟩ := exists_sight (l.comap Subtype.val_injective (by simpa : Set.range (Subtype.val : s → ℕ) ∈ l)) whole pos
  obtain ⟨φ, gen, e⟩ := h.sight tendsto_comap V (fun t => ⟨whole t, kill t, this t⟩) pos
  have := gen.tendsto_sol (r := 1) steady good (fam _ whole) side (fun _ => .id _) (by simp) hd (fun t i k => ((isUnitLayout_at_each_place t k).1 i).trans (one_mul _).symm) (fun t k => (isUnitLayout_at_each_place t k).2) m
    (f := f) (f' := fun t j p => (f j p).1.2 t) fun j => ⟨1, ⟨1, map_one V.ψ⟩, by simp [e]⟩
  obtain ⟨t, lt⟩ := (this.eventually (eventually_abs_sub_lt _ hε)).exists
  rw [dimAt_one, div_sub' (pos t).ne', abs_div, abs_of_pos (pos t), div_lt_iff₀ (pos t), mul_comm] at lt
  simp only [show ∀ m : T.Mark, m.turn (fun _ => .id _) = m by simp [funext_iff, Blocks.Mark.turn, MvPolynomial.map_id]] at lt
  exact (bad t).not_gt lt

theorem atMost {μ : ∀ t {Λ : Type} [Ring Λ] (Q : (v t).Value Λ), (T.Var → ℕ) → Module.End Λ (M t Q)}
    (shift : ∀ t {Λ : Type} [Ring Λ] (Q : (v t).Value Λ) N, Shifting (M t Q) (top t Q N) (mark t Q) (μ t Q)) {b} (div : T.Divides b) (le : ∀ k, b ≤ d k) (ε) (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : (v t).Value Λ) (N), Q.Fine (v t).π N → ∀ P g,
      (∀ n : ℕ, P (g + n : ℤ) = (M t Q).sol (mark t Q) (W.map (·.1.2 t)) (top t Q N (d · + n))) →
        Contract.defect (fun j => (μ t Q (T.exponents (Pi.single j 1))).compLeft α) P g ≤ (γ.defect (W.map (·.1.1)) (d ·) + ε) * rlen Λ N := by
  classical
  obtain ⟨n, m, f, rfl⟩ := exists_range fin
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (2 + card (Face T))
  have pos (n k) := Nat.add_pos_left (hd k) n
  filter_upwards [h.near steady good side isUnitLayout_at_each_place @fam (Set.finite_range fun j => (cycleMarks α m j, cycleCoefs f j)) (pos (T.width + 1)) δ hδ,
    eventually_all.2 fun x : Face T => h.near steady good side isUnitLayout_at_each_place @fam fin (pos x.card) δ hδ] with t x y Λ _ _ Q N ⟨whole, kill, _⟩ P g eq
  have (d : T.ι → ℕ) := ((fam (fun _ : Unit => t) fun _ => whole).finLen () d).1
  have ex := homology_dimAt (r := 1) γ div le (by simp) m fun j p => (f j p).1.1
  replace x := (abs_le.1 (x Q N kill whole GaussianVarieties.Fibre.FinLen.out)).2
  replace y := Finset.sum_le_sum (s := .univ) fun T _ => (abs_le.1 (y T Q N kill whole GaussianVarieties.Fibre.FinLen.out)).1
  simp only [Problem.map_range, dimAt_one, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show ∀ j p, (cycleCoefs (S := T) f j p).1.1 = cycleCoefs (fun j p => (f j p).1.1) j p from map_cycleCoefs ((AlgHom.fst ..).comp lifts.val) f,
    show ∀ j p, (cycleCoefs (S := T) f j p).1.2 t = cycleCoefs (fun j p => (f j p).1.2 t) j p from
      map_cycleCoefs ((Pi.evalAlgHom _ _ t).comp ((AlgHom.snd ..).comp lifts.val)) f] at x y ex eq ⊢
  rw [show γ.defect _ _ = _ from .trans (by simp [Germs.defect, Blocks.vol, ceil_mul]) ex]
  linarith [show _ ≤ 2 * solLen .. - ∑ _, solLen .. from (shift t Q N).defect_le m _ eq,
    mul_le_mul_of_nonneg_right small.le (show 0 ≤ rlen Λ N from ENNReal.toReal_nonneg)]
end

variable (suits : Suits A S C)
include suits

theorem generic (Y : Variety A) [e' : Embedded Y T] [Jets.Base Y] {s} {K : ∀ t, Layout T (v t).toLocal} {W : Problem T lifts α} {b : T.ι → ℕ}
    (mem : ∀ k, T.factor k ∈ Set.range S.factor) (isUnitLayout_at_each_place : ∀ t, (v t).IsUnitLayout s (K t)) (fin : W.Finite) (pos : ∀ k, 0 < b k) : ∀ ε > 0, ∀ᶠ t in l,
    (v t).Near ε (γ.dim (W.map (·.1.1)) (b ·)) fun {Λ} _ _ Q N => rlen Λ (((K t).sec Y Q).sol ((K t).mark Y Q ⊥) (W.map (·.1.2 t)) (topAt Y (K t) Q N b)) :=
  h.near steady (fun k => suits.good _ (.inr (mem k))) (M := fun t _ _ Q => ((K t).sec Y Q).toValue) (top := fun t _ _ => topAt Y (K t)) (mark := fun t _ _ Q => (K t).mark Y Q ⊥)
    s (fun t => isUnitLayout_at_each_place_iff (isUnitLayout_at_each_place t)) (fun ι => family Y (K <| ι ·)) fin pos

variable {side : S.ι → Bool} {L : ∀ t, Layout S (v t).toLocal} (isUnitLayout_at_each_place : ∀ t, (v t).IsUnitLayout side (L t))

include isUnitLayout_at_each_place in
theorem dim {W : Problem S lifts α} {b : ℕ} (fin : W.Finite) (pos : 0 < b) : ∀ ε > 0, ∀ᶠ t in l,
    (v t).Near ε (γ.dim (W.map (·.1.1)) b) fun {Λ} _ _ Q N => rlen Λ ((L t).sol X Q N (W.map (·.1.2 t)) b) := fun ε p =>
  (h.generic steady suits X (by simp) isUnitLayout_at_each_place fin (fun _ => pos) ε p).mono fun t k _ _ _ Q N => by dsimp only; rw [Layout.sol, top_eq]; exact k Q N

include isUnitLayout_at_each_place in
theorem defect {W : Problem S lifts α} {b : ℕ} (fin : W.Finite) (pos : 0 < b) (div : S.Divides b) : ∀ ε > 0, ∀ᶠ t in l, (v t).AtMost (γ.defect (W.map (·.1.1)) b + ε) fun Q N =>
    Contract.defect (fun j => ((L t).axis X Q (S.axis j)).compLeft α) (fun g => (L t).sol X Q N (W.map (·.1.2 t)) g) b := fun ε p => by
  filter_upwards [h.atMost steady (fun k => suits.good _ (.inr ⟨k, rfl⟩)) (M := fun t _ _ Q => ((L t).sec X Q).toValue) (top := fun t _ _ => topAt X (L t))
    (mark := fun t _ _ Q => (L t).mark X Q ⊥) side (fun t => isUnitLayout_at_each_place_iff (isUnitLayout_at_each_place t)) (fun ι => family X (L <| ι ·)) fin (fun _ => pos)
    (fun t _ _ _ _ => shifting X (L t) (suits.cancels S (.inl rfl) X)) div (fun _ => le_rfl) ε p] with t k Λ _ _ Q N kill whole fin
  simp only [axis_eq, ← exponents_single]
  exact k Q N ⟨whole, kill, ⟨fin⟩⟩ _ _ fun n => by rw [← Nat.cast_add, Int.cast_natCast, Layout.sol, top_eq]

theorem generic₂ {T' : Blocks} (Y Y' : Variety A) [Embedded Y T] [Embedded Y' T'] [Jets.Base Y] [Jets.Base Y'] {s s'} {K : ∀ t, Layout T (v t).toLocal}
    {K' : ∀ t, Layout T' (v t).toLocal} (mem : {T, T'} ⊆ ({S, C.blocks false} : Set Blocks)) (isUnitLayout_at_each_place : ∀ t, (v t).IsUnitLayout s (K t)) (lays' : ∀ t, (v t).IsUnitLayout s' (K' t))
    {W : Problem (T.prod T') lifts α} {a b : ℕ} (fin : W.Finite) (ha : 0 < a) (hb : 0 < b) (div : (T.prod T').Divides (min a b)) : ∀ ε > 0, ∀ᶠ t in l,
      ((v t).Near ε (γ.dim (W.map (·.1.1)) (Sum.elim a b)) fun {Λ} _ _ Q N => rlen Λ ((K t).sol₂ Y Q N (K' t) Y' (W.map (·.1.2 t)) a b)) ∧
      (v t).AtMost (γ.defect (W.map (·.1.1)) (Sum.elim a b) + ε) fun Q N => Contract.defect (fun j => ((K t).axis₂ Y Q (K' t) Y' ((T.prod T').axis j)).compLeft α)
        (fun g => (K t).sol₂ Y Q N (K' t) Y' (W.map (·.1.2 t)) (a + g) (b + g)) 0 := fun ε p => by
  rw [Set.pair_subset_iff] at mem
  have good {T} (m : T ∈ ({S, C.blocks false} : Set Blocks)) (k) : GoodOver A (T.factor k) := suits.good _ (by obtain rfl | rfl := m; exacts [.inr ⟨k, rfl⟩, .inl rfl])
  have hd : ∀ k : (T.prod T').ι, 0 < Sum.elim (fun _ => a) (fun _ => b) k := Sum.rec (fun _ => ha) fun _ => hb
  have both (t) : ∀ k : (T.prod T').ι, (∀ i, Sum.elim ((K t).u i) ((K' t).u i) k = (T.prod T').units (unitOn (v t) (Sum.elim s s' k) i) k) ∧
    Sum.elim (K t).conj (K' t).conj k = if (T.prod T').moving k then conjOn (v t) (Sum.elim s s' k) else .id _ := Sum.rec (isUnitLayout_at_each_place_iff (isUnitLayout_at_each_place t)) (isUnitLayout_at_each_place_iff (lays' t))
  let top (t) {Λ : Type} [Ring Λ] (Q : (v t).Value Λ) (N) (d : (T.prod T').ι → ℕ) := topAt Y' (K' t) ((K t).sec Y Q).toValue (topAt Y (K t) Q N (d <| .inl ·)) (d <| .inr ·)
  let mark (t) {Λ : Type} [Ring Λ] (Q : (v t).Value Λ) (m : (T.prod T').Mark) := (K' t).mark Y' ((K t).sec Y Q).toValue ((K t).mark Y Q ⊥ (m <| .inl ·)) (m <| .inr ·)
  rw [show (Sum.elim a b : (T.prod T').ι → ℝ) = fun k : (T.prod T').ι => ((Sum.elim (fun _ => a) (fun _ => b) k : ℕ) : ℝ) by ext (_ | _) <;> rfl]
  filter_upwards [h.near (T := T.prod T') steady (Sum.rec (good mem.1) (good mem.2)) (M := fun t _ _ Q => ((K t).sec₂ Y Q (K' t) Y').toValue) (top := @top) (mark := @mark) _ both
    (fun ι => family₂ Y Y' (K <| ι ·) (K' <| ι ·)) fin hd ε p,
    h.atMost (T := T.prod T') steady (Sum.rec (good mem.1) (good mem.2)) (M := fun t _ _ Q => ((K t).sec₂ Y Q (K' t) Y').toValue) (top := @top) (mark := @mark) _ both
    (fun ι => family₂ Y Y' (K <| ι ·) (K' <| ι ·)) fin hd (fun t _ _ _ _ => (shifting Y (K t) (suits.cancels T mem.1 Y)).prod Y' (K' t) (suits.cancels T' mem.2 Y')
      (Layout.whole_mark Local.Value.whole_bot)) div (Sum.rec (fun _ => min_le_left ..) fun _ => min_le_right ..) ε p] with t x y
  refine ⟨fun Q N => ?_, fun Q N kill whole fin => ?_⟩
  · dsimp only; rw [Layout.sol₂, top_eq, top_eq]; exact x Q N
  simp only [exponents_single] at y
  simp only [Layout.axis₂, axis_eq]
  exact y Q N ⟨whole, kill, ⟨fin⟩⟩ _ _ fun n => by rw [zero_add, Int.cast_natCast, ← Nat.cast_add, ← Nat.cast_add, Layout.sol₂, top_eq, top_eq]; rfl

end ShallowLines

namespace DeepLines
variable {v : Place A} {Λ : ℕ → Type} [∀ n, Ring (Λ n)] [∀ n, BigLength (Λ n)] {deep : ∀ n, v.Value (Λ n)} {row : ℕ → ∀ {α : Type} [Fintype α], (α → F) → α → v.Coef}
  {tame : Subalgebra Qbar F} (h : DeepLines γ tame v deep row) (steady : Steady) (suits : Suits A S C) (one : ∀ n, moduleLength (Λ n) (deep n) = 1)
include steady suits one

theorem tendsto (Y : Variety A) [Embedded Y T] [Jets.Base Y] {side} {L : Layout T v.toLocal} (mem : ∀ k, T.factor k ∈ Set.range S.factor) (isUnitLayout_at_each_place : v.IsUnitLayout side L)
    {l} {V : Sight l deep fun _ => ⊤} {φ} (gen : V.Generic γ φ tame.val (fun _ _ => v.N) fun _ _ => .id _) {d : T.ι → ℕ} (pos : ∀ k, 0 < d k) (m : J → T.Mark) {f : J → α → tame}
    {f' : ℕ → J → α → v.Coef} (hf : ∀ j, V.Lifts φ (f' · j) (f j)) :
    Tendsto (fun n => rlen (Λ n) ((L.sec Y (deep n)).sol (L.mark Y _ ⊥) (.range fun j => (m j, f' n j)) (topAt Y L _ ⊤ d))) l
      (𝓝 (γ.dimAt (v.scale side) (.range fun j => ((m j).turn L.conj, (f j ·))) d)) :=
  have (n : ℕ) : FinLen (Λ n) (⊤ : Submodule (Λ n) (deep n)) := ⟨by simp [one]⟩
  (gen.tendsto_sol steady (fun k => suits.good _ (.inr (mem k))) (family Y (fun _ => L) fun _ _ _ _ => trivial) side L.conj
    (fun k => by unfold Place.scale; split_ifs <;> simp) pos (fun _ => isUnitLayout_at_each_place.u) (by simp) m hf).congr fun n => by simp [rlen, one]

include h

theorem dim (Y : Variety A) [e' : Embedded Y T] [Jets.Base Y] {side L} {W : Problem T F α} {b : T.ι → ℕ} (mem : ∀ k, T.factor k ∈ Set.range S.factor) (isUnitLayout_at_each_place : v.IsUnitLayout side L)
    (fin : W.Finite) (sub : ∀ c ∈ W, ∀ a, c.2 a ∈ tame)
    (pos : ∀ k, 0 < b k) : Tendsto (fun n => rlen (Λ n) ((L.sec Y (deep n)).sol (L.mark Y _ ⊥) (Prod.map id (row n) '' W)
      ((deep n).part _ _ fun i => Y.deg (e'.degree fun k => b k * L.u i k)))) atTop (𝓝 (γ.dimAt (v.scale side) (Prod.map (.turn L.conj) id '' W) b)) := by
  obtain ⟨_, m, f, rfl⟩ := exists_range fin
  obtain ⟨f, rfl⟩ : ∃ g : _ → α → tame, (fun j a => (g j a).1) = f := ⟨fun j a => ⟨_, sub _ ⟨j, rfl⟩ a⟩, rfl⟩
  refine (tendsto_iff_ultrafilter ..).2 fun l le => ?_
  obtain ⟨V, φ, gen, lifts⟩ := h l le
  rw [← Set.range_comp]
  exact (tendsto steady suits one Y mem isUnitLayout_at_each_place gen pos m fun j => lifts (f j)).congr fun n => by
    rw [← Set.range_comp, topAt, inf_of_le_right (by simp [Local.Value.sub])]; rfl

theorem defect {side L} (isUnitLayout_at_each_place : v.IsUnitLayout side L) {W : Problem S F α} {b : ℕ} (fin : W.Finite) (sub : ∀ c ∈ W, ∀ a, c.2 a ∈ tame)
    (pos : 0 < b) (div : S.Divides b) : ∀ ε > 0, ∀ᶠ n in atTop,
    Contract.defect (fun j => (L.axis X (deep n) (S.axis j)).compLeft α) (fun g => L.sol X _ ⊤ (Prod.map id (row n) '' W) g) b ≤
      γ.defectAt (v.scale side) (Prod.map (.turn L.conj) id '' W) b + ε := fun ε hε => by
  classical
  obtain ⟨_, m, f, rfl⟩ := exists_range fin
  obtain ⟨f, rfl⟩ : ∃ g : _ → α → tame, (fun j a => (g j a).1) = f := ⟨fun j a => ⟨_, sub _ ⟨j, rfl⟩ a⟩, rfl⟩
  refine mem_iff_ultrafilter.2 fun l le => ?_
  obtain ⟨V, φ, gen, lifts⟩ := h l le
  have lim := ((tendsto steady suits one X (by simp) isUnitLayout_at_each_place gen (fun _ => Nat.add_pos_left pos (S.width + 1)) (cycleMarks α m) (f := cycleCoefs f)
    (f' := fun n => cycleCoefs fun j => row n (f j ·)) ?_).const_mul 2).sub (tendsto_finsetSum .univ fun (T : Face S) _ =>
      tendsto steady suits one X (by simp) isUnitLayout_at_each_place gen (fun _ => Nat.add_pos_left pos T.card) m fun j => lifts (f j))
  · simp only [turn_cycleMarks, show ∀ j p, (cycleCoefs (S := S) f j p).1 = cycleCoefs (fun j p => (f j p).1) j p from map_cycleCoefs tame.val f] at lim
    rw [← homology_dimAt (d := fun _ => b) γ div (fun _ => le_rfl) fun k => by unfold Place.scale; split_ifs <;> simp] at lim
    refine (lim.eventually_le_const (lt_add_of_pos_right _ hε)).mono fun n k => ?_
    have : FinLen (Λ n) (⊤ : Submodule (Λ n) (deep n)) := ⟨by simp [one]⟩
    have (d : S.ι → ℕ) := ((family (N := fun _ => (⊤ : Submodule (Λ n) (deep n))) X (fun _ : Unit => L) fun _ _ _ _ => trivial).finLen () d).1
    simp only [axis_eq, ← exponents_single, ← Set.range_comp]
    exact ((shifting X L (suits.cancels S (.inl rfl) X)).defect_le m _ fun n => by rw [← Nat.cast_add, Int.cast_natCast, Layout.sol, top_eq]; rfl).trans k
  rintro ⟨T, j | ⟨_ | _, a⟩⟩
  · exact (lifts (f j)).imp fun z h => ⟨h.1, fun p => by simp only [cycleCoefs]; split_ifs <;> simp [h.2, ← Pi.zero_def]⟩
  all_goals exact ⟨1, ⟨1, map_one V.ψ⟩, fun p => by simp only [cycleCoefs]; split_ifs <;> simp [← Pi.zero_def, ← Pi.one_def, ← Pi.intCast_def]⟩

end DeepLines
end GaussianVarieties.Transfer
