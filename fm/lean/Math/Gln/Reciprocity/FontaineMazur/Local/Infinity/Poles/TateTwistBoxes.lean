import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.SmallHeightBoxes
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.BarycentreLemmas
import Gln.Reciprocity.FontaineMazur.Local.Lattice.DiagonalCongruence

noncomputable section

open Real Filter MeasureTheory NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Boxes FontaineMazurTheory.Local.Lattice
open FontaineMazurTheory.Character (IsGoodFrobenius)
open FontaineMazurTheory.Traces (Points logRange)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.Poles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] {V : Rep T B ι} {bad : Finset ℕ}

open Generation (meanScale)

section Maps

variable {R : Type} [CommRing R] {n : ℕ} {γ γ' : Gal(Ω/ℚ)}

@[simps!] def rightMul (a : Matrix ι ι R) : Reg ι R 1 →+ Reg ι R 1 := .mk' (fun m => (m.1 * a, 0)) (by simp [add_mul])

@[simps!] def traceOf (a : Matrix ι ι R) : Reg ι R 1 →+ Digit R 1 := .mk' (fun m => ((a * m.1).trace, 0)) (by simp [mul_add])

theorem ext_fst {X Y : Type} [Subsingleton Y] {a b : X × Y} (h : a.1 = b.1) : a = b := Prod.ext h (Subsingleton.elim ..)

theorem form_eq (g : Pt K) : form (M := 1) (V.matrix n g) = traceOf (reduced V n (T.gal g.sheet)) :=
  funext fun m => ext_fst <| by simp [form, dig, Matrix.trace, Matrix.mul_apply, Prod.fst_sum, lifts, Lattice.lift, entry, Rep.matrix, reduced]

@[simp] theorem reduced_one : reduced V n 1 = 1 := V.map_eq_one (one_mem _)

theorem reduced_mul (h : γ ∈ V.sub) (h' : γ' ∈ V.sub) : reduced V n (γ * γ') = reduced V n γ * reduced V n γ' := by
  simp only [reduced, V.adic_mul h h', Matrix.map_mul]

theorem reduced_eq (h : γ ∈ V.sub) (near : γ⁻¹ * γ' ∈ V.level n) : γ' ∈ V.sub ∧ reduced V n γ' = reduced V n γ := by
  rw [← mul_inv_cancel_left γ γ', reduced_mul h (V.of_mem near).1]
  exact ⟨mul_mem h (V.of_mem near).1, (congrArg _ (V.map_eq_one near)).trans (mul_one _)⟩

theorem trace_reduced : (reduced V n γ).trace = Ideal.Quotient.mk _ (V.adic γ).trace := by simp [reduced, Matrix.trace]

variable (V) in
theorem isOpen_sub : IsOpen (V.sub : Set Gal(Ω/ℚ)) := Subgroup.isOpen_mono (H₁ := (V.level 0).toSubgroup) (fun _ h => (V.of_mem h).1) (V.level 0).isOpen

variable (B) in
abbrev ball (n : ℕ) (r : ℝ) : Set (Digit (Res B n) 1) := digitSet B (Classical.arbitrary _) n 1 fun _ => r

theorem exists_of_mem_ball {r z} (h : z ∈ ball B n r) : ∃ a, ‖B.emb a‖ ≤ exp r ∧ z = (residue B n a, 0) := by
  obtain ⟨a, le, rfl⟩ := h
  exact ⟨a, (pi_norm_le_iff_of_nonneg (exp_pos _).le).2 le, ext_fst rfl⟩

end Maps

variable {I J : Type} {S : Scale I} {S' : Scale J} {n : I → ℕ} {r r' x x' y : I → ℝ}

theorem depth_pos {a : ℝ} {δ : Λ} (ha : 0 < a) (h : 0 < δ) : 0 < a • δ := (smul_nonneg ha.le h.le).lt_of_ne' (smul_ne_zero ha.ne' h.ne')

variable (S S') in
structure LiesOver (p : J → I) : Prop where
  small : ∀ {f}, S.Small f → S'.Small fun j => f (p j)
  bounded : ∀ {f}, S.Bounded f → S'.Bounded fun j => f (p j)

theorem liesOver_comap (p : J → I) : LiesOver S (S.comap p) p := ⟨(·.comap p), (·.comap p)⟩

variable (S) in
theorem liesOver_mean {W : I → Type} [∀ i, Fintype (W i)] {d : ∀ i, W i → Λ} (h pos) : LiesOver S (meanScale S (d := d) h pos) Sigma.fst :=
  ⟨Small.mean, Bounded.mean⟩

theorem LiesOver.length {p : J → I} (o : LiesOver S S' p) (n : I → ℕ) [h : IsLength S n] : IsLength S' fun j => n (p j) := ⟨o.bounded h.1⟩

theorem within_ball {X : I → Type} {a : ∀ i, X i → 𝓞 B.E} {e : I → ℝ} (small : S.Small fun i => e i - r i)
    (le : ∀ i x, ‖B.emb (a i x)‖ ≤ exp (e i)) : S.Within (fun i x => (residue B (n i) (a i x), 0)) fun i => ball B (n i) (r i) :=
  (Sized.within_digitSet (Classical.arbitrary _) n (fun _ => 1) (sized_of_small (r := fun i _ => r i) small fun i x w =>
    (norm_le_pi_norm _ w).trans (by simpa using le i x))).of_eq fun _ _ => ext_fst rfl

theorem isShape (hr : ∀ i, r i ∈ Set.Icc 0 (n i * log 2)) : IsShape (B := B) S n (fun _ => 1) fun i _ => r i :=
  ⟨small_of_nonpos fun i => by have := (hr i).1; simp; positivity, small_of_nonpos fun i => by
    rw [← sum_sub_radix]
    exact Finset.sum_nonpos fun w _ => by grw [← B.two_le_norm_radix w]; linarith [(hr i).2]⟩

variable [Registers G] {β : I → G.points.Pairing} [∀ i, (β i).IsLocal]

variable (G B S n r) in
theorem represents_ball : S.Represents (P := fun _ => G.points) (fun i => G.points.ofSet (ball B (n i) (r i))) fun i => ball B (n i) (r i) :=
  (isApprox_digitSet _ n (fun _ => 1) _).represents

variable (B n r) in
abbrev ballGroup (E : Elements S (P := fun _ => G.points) β) := E.group fun i => G.points.ofSet (ball B (n i) (r i))

variable (G S r) in
theorem represents_preimage (a : ∀ i, Matrix ι ι (Res B (n i))) :
    S.Represents (P := fun _ => G.points) (fun i => G.points.ofSet (almostPreimage (traceOf (a i)) (ball B (n i) (r i))))
      fun i => almostPreimage (traceOf (a i)) (ball B (n i) (r i)) :=
  ((represents_ball G B S n r).approx.preimage (isAlmostHom _)).represents

theorem mem_preimage [IsLength S n] (E : Elements S (P := fun _ => G.points) β) {a : ∀ i, Matrix ι ι (Res B (n i))} {m} :
    (m ∈ E.group fun i => G.points.ofSet (almostPreimage (traceOf (a i)) (ball B (n i) (r i)))) ↔
      E.map (fun i => traceOf (a i)) m ∈ ballGroup B n r E := by
  rw [(represents_ball G B S n r).group_preimage E (isAlmostHom _) (represents_preimage G S r a), ← E.almostHomMap_hom_eq_map]; rfl

variable (V bad) in
structure Settings where
  twist : IsTwist V bad
  Q : Classes K ι
  mem_sub : ∀ k, k ∈ Q.sub ↔ T.gal k ∈ V.sub
  shift : ℕ
  setting : ∀ n, Setting T.toSites G Q (Res B n) 1
  ρ_eq : ∀ n, (setting n).ρ = V.matrix n
  gauge_eq : ∀ n, (setting n).gauge = T.gauge (V.level (n + shift)) 0
  bad_eq : ∀ n, (setting n).bad = bad
  rate : ℝ
  two_le : 2 ≤ rate
  discr_le : ∀ n : ℕ, logRootDiscr (V.level (n + shift)).Fixed ≤ rate * (n + 1)
  card_le : ∀ n : ℕ, log (Nat.card (Reg ι (Res B n) 1)) ≤ rate * (n + 1)
  far_eq : ∃ C C' : ℕ, ∀ n, (setting n).far = C * log (rate * (n + 1)) + C'

variable [Nonempty ι]

theorem IsTwist.nonempty_settings (h : IsTwist V bad) : Nonempty (Settings V bad) := by
  obtain ⟨Q, e, C, C', mem, ex⟩ := V.exists_setting
  obtain ⟨c, two, curves⟩ := T.exists_curves
  obtain ⟨d, discr⟩ := h.discr
  have unit := B.unit_pos
  have discr' (k : ℕ) : logRootDiscr (V.level (k + e)).Fixed ≤ |d| * (e + 1) * (k + 1) := by
    grw [discr, mul_assoc]; gcongr; exacts [le_abs_self d, by push_cast; nlinarith [show (0 : ℝ) ≤ k * e by positivity]]
  obtain ⟨L, ⟨L2, hd⟩, hc, hι, hb⟩ := (((eventually_ge_atTop 2).and (eventually_ge_atTop (|d| * (e + 1)))).and
    ((eventually_ge_atTop (c * (1 + |d| * (e + 1)))).and ((eventually_ge_atTop (Nat.card ι ^ 2 * B.unit)).and
      (bad.eventually_all.2 fun p _ => eventually_ge_atTop (p : ℝ))))).exists
  have card (k : ℕ) : log (Nat.card (Reg ι (Res B k) 1)) ≤ L * (k + 1) := by
    grw [log_card_reg, ← hι, mul_assoc]; gcongr; simp; linarith
  have small (k : ℕ) : ∀ p ∈ bad, (p : ℝ) ≤ L * (k + 1) := fun p m => by nlinarith [hb p m, k.cast_nonneg (α := ℝ)]
  choose 𝒞 _ sub bounded using fun k => curves (V.level (k + e)) 0 (.inl rfl)
  choose X hρ gauge hbad far _ using fun k => ex k 1 le_rfl (by simp) (bounded k (L * (k + 1))
    (by grw [← hc, mul_assoc c]; gcongr; simp; linarith [discr' k, k.cast_nonneg (α := ℝ)]) fun p m => small k p (h.ramified _ m))
    (card k) bad ((sub k).trans (Finset.union_subset h.bad_subset (h.ramified _))) (small k) _ le_rfl
  exact ⟨h, Q, mem, e, X, hρ, gauge, hbad, L, L2, fun k => by grw [discr', hd], card, C, C', far⟩

namespace Settings

variable (F : Settings V bad)

abbrev far (n : ℕ) : ℝ := (F.setting n).far

abbrev level (n : ℕ) : Level Ω := V.level (n + F.shift)

def boxAt (n : ℕ) (r : ℝ) (x : Pt K) (y : ℝ) : G.points.Point (Reg ι (Res B n) 1) :=
  bary ((F.setting n).cells x (.central y)).apart fun k => datum G.points (Fintype.card (ι × ι)) false <|
    G.points.ofSet (almostPreimage (traceOf (reduced V n (T.gal ((F.setting n).pt k).sheet))) (ball B n r))

abbrev box (n : ℕ) (r x y : ℝ) := F.boxAt n r (.central (x + 3 * F.far n)) y

structure IsPlace (n : ℕ) (l : ℝ) (v : T.Place) : Prop where
  frobenius : IsGoodFrobenius bad (T.prime v) (T.gal (T.sheet v))
  mem : T.gal (T.sheet v) ∈ V.sub
  near : |log (T.prime v) - l| ≤ 3 * F.far n + 3

theorem far_pos (n : ℕ) : 0 < F.far n := two_pos.trans_le (F.setting n).two_le

theorem level_le (n : ℕ) : F.level n ≤ V.level n := V.antitone (Nat.le_add_right ..)

theorem of_cell {n x y k v} (ne : ((F.setting n).cells (.central (x + 3 * F.far n)) (.central y)).fn k v ≠ 0) :
    F.IsPlace n (x - y) v ∧ reduced V n (T.gal (T.sheet v)) = reduced V n (T.gal ((F.setting n).pt k).sheet) := by
  obtain ⟨prime, good, -, near⟩ := (F.setting n).fits _ _ k v ne
  rw [F.gauge_eq, (F.setting n).rep_eq, pow_one] at near
  have u := abs_lt.1 ((abs_u_sub_le ..).trans_lt near)
  have mem : ((F.setting n).pt k).sheet ∈ F.Q.sub := by simpa using mul_mem (F.Q.base_mem ((F.setting n).cls k)) (F.Q.le ((F.setting n).cls_mem k))
  have ⟨sub, eq⟩ := reduced_eq (n := n) (γ' := T.gal (T.sheet v)) ((F.mem_sub _).1 mem)
    (F.level_le n (by simpa [Sites.frob] using (of_len_lt near).1))
  refine ⟨⟨⟨prime, F.bad_eq n ▸ good, T.isFrobenius v prime⟩, sub, abs_le.2 ?_⟩, eq⟩
  have := abs_le.1 ((F.setting n).abs_u_le k)
  simp [frob_u] at u
  constructor <;> linarith [F.far_pos n]

variable (S) [len : IsLength S n]

variable (n) in
theorem small_log : S.Small fun i => log (F.rate * (n i + 1)) :=
  have := F.two_le
  ((len.1.add (S.small_const 1).bounded).const_mul F.rate).small_log fun _ => by positivity

variable (n) in
theorem small_far : S.Small fun i => F.far (n i) :=
  have ⟨C, C', h⟩ := F.far_eq
  (((F.small_log S n).const_mul C).add (S.small_const C')).mono fun _ => (h _).le

theorem isBoxAt {x : I → Pt K} (le : ∀ i, y i + 3 * F.far (n i) ≤ (x i).u) :
    IsBox S (fun i => F.setting (n i)) (fun i => ball B (n i) (r i)) false x (fun i => .central (y i)) fun i => F.boxAt (n i) (r i) (x i) (y i) := by
  refine IsBar.isBox ⟨_, ?_, short_of_eq fun _ => rfl⟩ (isSystem_cells (F.small_far S n) le)
  simpa [figure, F.ρ_eq, form_eq, Scheme.rep_eq] using represents_preimage G (S.comap Sigma.fst)
    (fun j : Σ i, (F.setting (n i)).Cell => r j.1) fun j => reduced V (n j.1) (T.gal ((F.setting (n j.1)).pt j.2).sheet)

variable (hr : ∀ i, r i ∈ Set.Icc 0 (n i * log 2)) (le : ∀ i, y i ≤ x i)

include le in
theorem isBox : IsBox S (fun i => F.setting (n i)) (fun i => ball B (n i) (r i)) false (fun i => .central (x i + 3 * F.far (n i)))
    (fun i => .central (y i)) fun i => F.box (n i) (r i) (x i) (y i) := F.isBoxAt S (by simpa using le)

include hr

theorem admits : Admits S (fun i => F.setting (n i)) (fun i => ball B (n i) (r i))
    fun kind i => Lattice.power B (n i) (cutAt (B := B) (n i) 1 (fun _ => r i) kind) := by
  refine ⟨F.small_far S n, (isShape hr).isDigitSet _, Rep.HasTraces.tracesMap (V := V) (bad := bad) (b := 1) (real := False) ?_
    (fun k => (F.mem_sub k).1) (fun _ => F.ρ_eq _) (fun _ => (F.bad_eq _).ge) (by simpa using S.small_const 0)
    (fun _ => by simpa using S.small_const 0) (by simp)⟩
  refine F.twist.traces.imp fun C h v hp good κ mem => ?_
  simpa using h _ (T.gal (κ⁻¹ * T.sheet v * κ)) 1 ⟨hp, good, by simpa using (T.isFrobenius v hp).conj (T.gal κ)⁻¹⟩ (by rwa [pow_one])

variable {S} in
theorem trace_mem (E : Elements S (P := fun _ => G.points) β) {m} (mem : m ∈ E.group fun i => F.box (n i) (r i) (y i) (y i)) :
    E.map (fun _ => traceOf 1) m ∈ ballGroup B n r E := by
  have h := F.admits S hr
  have b := F.isBox S (n := n) (r := r) (x := y) fun _ => le_rfl
  have far := (F.small_far S n).const_mul 3
  obtain ⟨Z, b'⟩ := h.exists_isBox true (x := fun i => .central (y i)) (y := fun i => .central (y i + 3 * F.far (n i))) (by simpa using far)
  have rep := represents_preimage G S r fun i => (1 : Matrix ι ι (Res B (n i)))
  rw [E.group_eq_of_dist (h.isCrudeSubgroup b).self (h.short_dual b b')] at mem
  exact (mem_preimage E).1 <| Sharp.le_group rep.isSharp (h.isCrudeSubgroup b') (h.diagonal b'
    (tame_central (u := fun i => -(3 * F.far (n i))) (by simpa [abs_of_pos (F.far_pos _)] using far)) (fun i => by ext <;> simp)
    (by simpa [figure, F.ρ_eq, form_eq] using rep) fun _ => noise_htLE_infoSubWhole _) E mem

include le

theorem sharp : S.IsSharp (P := fun _ => G.points) fun i => F.box (n i) (r i) (x i) (y i) := (F.admits S hr).isSharp (F.isBox S le)

theorem isLow : IsLow S (fun i => F.box (n i) (r i) (x i) (y i)) x :=
  IsLow.mono (fun hc => (F.admits S hr).exists_low (F.isBox S le) hc) (by simpa using (F.small_far S n).const_mul 3)

variable {S}

omit le in
theorem dim_eq (E : Elements S (P := fun _ => G.points) β) {x y Z} (b : IsBox S (fun i => F.setting (n i)) (fun i => ball B (n i) (r i)) false x y Z) :
    E.dim (E.group Z) = E.value fun i => Fintype.card (ι × ι) * ∑ _ : InfinitePlace B.E, 2 * r i := by
  have := (F.admits S hr).isCrudeSubgroup b
  rw [E.dim_group, ← E.value_neg, E.value_const_mul, ← E.value_eq ((isShape hr).small_log_ncard (Classical.arbitrary _)) fun _ => le_rfl, ← E.value_const_mul]
  exact E.value_eq ((F.admits S hr).mass b) fun k => by rw [← abs_neg]; simp [add_comm]

theorem mul_mem (E : Elements S (P := fun _ => G.points) β) {p : I → ℕ} (small : S.Small fun i => r i + log (p i) - r' i) {m}
    (mem : m ∈ E.group fun i => F.box (n i) (r i) (x i) (y i)) :
    E.map (fun i => rightMul (p i)) m ∈ E.group fun i => F.box (n i) (r' i) (x i) (y i) := by
  refine ((F.admits S hr).arrow_scale (F.isBox S le) (F.isBox S le) (isApprox_digitSet ..) (e := fun i => (p i, 0)) (mild_const ‖(0 : ℂ)‖)
    (maps_digitSet _ (a := fun i => p i) (d := fun _ => 1) (fun _ => one_pos) (mild_const _) (sized_of_small small fun i _ w => ?_)
      (by simp) (by simp))).map_mem _ mem fun i m => ext_fst ?_
  · simpa using (le_exp_log (p i)).trans_eq (congrArg exp (by ring : _ = r i + log (p i) - r' i + (r' i - r i)))
  · ext j l; simp [act, matrixDigits, lifts, Lattice.lift, entry, ← Matrix.diagonal_natCast, mul_comm]

theorem generate {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [S.Moderate A] {c : ∀ i, G.points.Point (A i)}
    (sharp : S.IsSharp (P := fun _ => G.points) c) (low : IsLow S c x) {θ : ∀ i, A i → Reg ι (Res B (n i)) 1} (hθ : S.IsAlmostHom θ)
    (each : ∀ {J : Type} {S' : Scale J} {p : J → I} {v : J → T.Place} {d : J → Λ}, LiesOver S S' p →
      (∀ j, F.IsPlace (n (p j)) (x (p j) - y (p j)) (v j)) →
      (IsOver T.primes S' (fun j => T.prime (v j)) d (fun j => y (p j)) fun j => x (p j) - y (p j)) →
      ∀ E : Elements S' fun j => G.pairingAt (d j), ∀ z ∈ E.group fun j => c (p j),
        E.inducedElementHom (fun j a => traceOf (reduced V _ (T.gal (T.sheet (v j)))) (θ (p j) a)) z ∈ ballGroup B (fun j => n (p j)) (fun j => r (p j)) E)
    (E : Elements S (P := fun _ => G.points) β) : ∀ z ∈ E.group c, E.inducedElementHom θ z ∈ E.group fun i => F.box (n i) (r i) (x i) (y i) := by
  have sys := isSystem_cells (X := fun i => F.setting (n i)) (x := fun i => .central (x i + 3 * F.far (n i)))
    (y := fun i => .central (y i)) (F.small_far S n) (by simpa using le)
  have fits i := (F.setting (n i)).fits (.central (x i + 3 * F.far (n i))) (.central (y i))
  choose W _ C f v ref fine using fun i => exists_refines (F.level (n i)) _ _ (exists_primes (fits i)).choose_spec
  have cell i k := F.of_cell ((ref i).ne_zero ((fine i).mem k))
  have pos i : 0 < totalSize (C i).depth := (ref i).total ▸ sys.pos i
  have crude := (F.sharp S hr le).1
  simp only [box, boxAt, ← (ref _).bary_eq, ← (cell _ _).2] at crude ⊢
  refine Poles.generate (fun i => (C i).apart) pos Fintype.card_pos (represents_preimage ..).isCrudeSubgroup crude sharp low
    (sys.total.mono fun i => le_abs.2 (.inr (by simp [(ref i).total, (F.far_pos _).le]))) hθ (fun E z m => ?_) E
  have o := liesOver_mean S (fun i => (C i).apart) pos
  have := o.length n
  have : (meanScale S (fun i => (C i).apart) pos).Moderate fun j => A j.1 := .mean ‹_›
  have card : (0 : ℝ) < Fintype.card (ι × ι) := Nat.cast_pos.2 Fintype.card_pos
  rw [mem_preimage, E.map_almostHomMap (hθ.pull o.small)]
  refine each o (fun j => (cell j.1 j.2).1) ⟨fun j => (cell _ _).1.frobenius.prime,
    (o.small (((F.small_far S n).const_mul 3).add (S.small_const 3))).mono fun j => (cell _ _).1.near,
    fun j => depth_pos card ((fine _).pos _), _, small_const _ (log (Fintype.card (ι × ι))), fun j => ?_⟩ E z m
  rw [add_comm, exp_add, exp_log card, mul_smul]
  exact smul_le_smul_of_nonneg_left ((fine _).depth_le (cell _ _).1.frobenius.prime fun w ne => ((ref _).fits (fits _) _ w ne).2.2.1) card.le

attribute [irreducible] boxAt

theorem congruent (le' : ∀ i, y i ≤ x' i) {W : I → Type} [∀ i, Fintype (W i)] {C : ∀ i, Probe T.toSites (W i)} {v : ∀ i, W i → T.Place}
    (fine : ∀ i, IsFine T (F.level (n i)) (C i) (v i)) {j : I → ℕ} (hj : ∀ i, 0 < j i) {top e : I → ℝ} (he : S.Small e)
    (place : ∀ i k w, (C i).fn k w ≠ 0 → (T.prime w).Prime ∧ T.prime w ∉ bad ∧ T.gal (T.sheet w) ^ j i ∈ V.sub ∧
      |j i * log (T.prime w) - (x' i - x i)| ≤ e i ∧ (C i).fn k w ≤ exp (top i))
    (low : S.Small fun i => top i - x i) (total : ∀ i, exp (top i) ≤ (1 + n i * B.unit) * totalSize (C i).depth)
    {pos : ∀ i, 0 < totalSize (C i).depth} {s : ℝ} (hs : 0 < s)
    (E : Elements (meanScale S (fun i => (C i).apart) pos) fun l => G.pairingAt (s • (C l.1).depth l.2)) {m}
    (mem : m ∈ E.group fun l => F.box (n l.1) (r l.1) (x' l.1) (y l.1)) :
    E.map (fun l => rightMul (reduced V _ (T.gal (T.sheet (v l.1 l.2)) ^ j l.1))) m ∈ E.group fun l => F.box (n l.1) (r l.1) (x l.1) (y l.1) := by
  have depth i k : T.chart (s • (C i).fn k) = s • (C i).depth k := T.chart.map_smul s ((C i).integrable k)
  let C' i : Probe T.toSites (W i) := ⟨fun k => s • (C i).fn k, fun k w => mul_nonneg hs.le ((C i).nonneg k w), fun k => ((C i).measurable k).const_smul s,
    fun k => ((C i).integrable k).smul s, fun a b => (C i).disjoint (right_ne_zero_of_mul a) (right_ne_zero_of_mul b),
    by simpa only [depth] using (C i).apart.smul fun _ _ => hs.le, fun k => T.frob (v i k) ^ j i⟩
  have depth i k : (C' i).depth k = s • (C i).depth k := depth i k
  have sum i : totalSize (C' i).depth = s * totalSize (C i).depth := by simp [totalSize, depth, Finset.mul_sum]
  have rep (w : T.Place) (j : ℕ) : T.frob w ^ j = ⟨j * log (T.prime w), T.sheet w ^ j⟩ := by
    induction j with
    | zero => ext <;> simp
    | succ j ih => rw [pow_succ, ih]; ext <;> simp [Sites.frob, add_mul, pow_succ]
  have nonneg i k : 0 ≤ ((C' i).rep k).u := by simp only [C', rep]; positivity
  have moved (S' : Scale (Σ i, W i)) [IsLength S' fun l => n l.1] := F.isBoxAt S' (n := fun l => n l.1) (r := fun l => r l.1) (y := fun l => y l.1)
    (x := fun l => (C' l.1).rep l.2 * .central (x l.1 + 3 * F.far (n l.1))) fun l => by simp; linarith [le l.1, nonneg l.1 l.2]
  have o := liesOver_mean S (fun i => (C i).apart) pos
  have := o.length n
  have := (liesOver_comap (S := S) (Sigma.fst (β := W))).length n
  have bounded := (F.sharp S hr le).1.bounded_norm_sq.comap (Sigma.fst (β := W))
  have hr' (l : Σ i, W i) := hr l.1
  have agree := (F.admits S hr).congruent (F.isBox S le) (C := C') (top := fun i => log s + top i) hj
    (fun i k w ne => by
      have ne := right_ne_zero_of_mul ne
      have ⟨prime, good, _, _, le⟩ := place i k w ne
      refine ⟨prime, (F.bad_eq _).symm ▸ good, by rw [exp_add, exp_log hs]; exact mul_le_mul_of_nonneg_left le hs.le, ?_⟩
      have : (T.gal (T.sheet (v i k)) ^ j i)⁻¹ * T.gal (T.sheet w) ^ j i ∈ F.level (n i) := by
        rw [← Level.res_eq_one, map_mul, map_inv, map_pow, map_pow, (fine i).res_eq ne, inv_mul_cancel]
      simp [F.gauge_eq, Gauge.dist, C', rep, (fine i).prime_eq ne, this])
    (fun i k => by linarith [nonneg i k]) (((S.small_const (log s)).add low).mono fun i => by simp; linarith [F.far_pos (n i)])
    (fun i => by
      have one : (1 : ℝ) ≤ Nat.card ι := Nat.one_le_cast.2 Nat.card_pos
      have := pos i; have := B.unit_pos
      grw [exp_add, exp_log hs, total, sum, mul_left_comm, log_card_reg, ← one]; simp)
    (W := fun i k => F.boxAt (n i) (r i) ((C' i).rep k * .central (x i + 3 * F.far (n i))) (y i))
    (u := fun i _ => F.box (n i) (r i) (x i) (y i)) (moved (S.comap Sigma.fst)) bounded
  simp only [share, sum, depth, size_smul, mul_div_mul_left _ _ hs.ne'] at agree
  have h := F.admits (meanScale S (fun i => (C i).apart) pos) hr'
  have b := F.isBox (meanScale S (fun i => (C i).apart) pos) (n := fun l => n l.1) (r := fun l => r l.1) fun l => le l.1
  have := h.isCrudeSubgroup b; have := h.isCrudeSubgroup (moved _)
  rw [E.eq_of_le_of_dim_le ((Sharp.group_le_iff (h.isSharp b) this E).2 <| E.value_nonpos <|
    ((h.isSharp b).2.add (Small.mean_of_sum (F := fun l => |(G.pairingAt (s • (C l.1).depth l.2)).pair (F.box (n l.1) (r l.1) (x l.1) (y l.1)) (F.box (n l.1) (r l.1) (x l.1) (y l.1)) -
      (G.pairingAt (s • (C l.1).depth l.2)).pair (F.box (n l.1) (r l.1) (x l.1) (y l.1)) (F.boxAt (n l.1) (r l.1) ((C' l.1).rep l.2 * .central (x l.1 + 3 * F.far (n l.1))) (y l.1))|)
      agree (small_of_nonpos (by simp)))).mono fun l => by grw [← le_abs_self, Points.Pairing.pair_self]; simp)
    (by rw [F.dim_eq hr' E b, F.dim_eq hr' E (moved _)])]
  have at' (l : Σ i, W i) := place _ _ _ ((fine l.1).mem l.2)
  refine (h.arrow_move (F.isBox _ fun l : Σ i, W i => le' l.1) (g := fun l => ⟨j l.1 * log (T.prime (v l.1 l.2)) - (x' l.1 - x l.1), T.sheet (v l.1 l.2) ^ j l.1⟩)
    ⟨fun l => by simpa [F.mem_sub] using (at' l).2.2.1, (o.small he).mono fun l => (at' l).2.2.2.1⟩ tame_one ?_).map_mem _ mem fun l m => ext_fst ?_
  · convert moved (meanScale S (fun i => (C i).apart) pos) using 2 <;> ext <;> simp [C', rep]; ring
  · simp [Setting.move, act_fst, F.ρ_eq, V.matrix_fst, reduced]

end Settings

end FontaineMazurTheory.Local.Infinity.Poles
