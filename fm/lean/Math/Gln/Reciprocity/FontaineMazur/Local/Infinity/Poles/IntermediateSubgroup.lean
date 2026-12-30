import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Scalars

noncomputable section

open Real Filter MeasureTheory NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Boxes FontaineMazurTheory.Local.Lattice
open FontaineMazurTheory.Character (IsGoodFrobenius)
open FontaineMazurTheory.Traces (Points logRange)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.Poles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] {V : Rep T B ι} {bad : Finset ℕ}

open Generation (meanScale)

theorem rightMul_rightMul {R : Type} [CommRing R] (a b : Matrix ι ι R) (m) : rightMul b (rightMul a m) = rightMul (a * b) m := by simp [mul_assoc]

theorem rightMul_one {R : Type} [CommRing R] (m : Reg ι R 1) : rightMul 1 m = m := ext_fst (mul_one _)

namespace IsTwist

variable (h : IsTwist V bad) (N : ℕ) {a b : Gal(Ω/ℚ)}

def integral (γ : Gal(Ω/ℚ)) : Matrix ι ι (Res B N) := (Ideal.Quotient.mk _ (h.cyclotomic.choose γ) : Res B N) • reduced V N γ

theorem integral_mul (ha : a ∈ V.sub) (hb : b ∈ V.sub) : h.integral N a * h.integral N b = h.integral N (a * b) := by
  simp only [integral, map_mul, reduced_mul ha hb, smul_mul_smul_comm]

theorem integral_eq_one (m : a ∈ V.level N) : h.integral N a = 1 := by
  rw [integral, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h.cyclotomic.choose_spec.1 N a m)), map_one, one_smul]
  exact V.map_eq_one m

open Classical in
def action (γ : Gal(Ω/ℚ)) : Reg ι (Res B N) 1 ≃+ Reg ι (Res B N) 1 :=
  if m : γ ∈ V.sub then
    ⟨⟨rightMul (h.integral N γ⁻¹), rightMul (h.integral N γ),
      fun _ => by rw [rightMul_rightMul, h.integral_mul N (inv_mem m) m, h.integral_eq_one N (by simp), rightMul_one],
      fun _ => by rw [rightMul_rightMul, h.integral_mul N m (inv_mem m), h.integral_eq_one N (by simp), rightMul_one]⟩, map_add _⟩
  else .refl _

theorem action_apply (m : a ∈ V.sub) (z) : h.action N a z = rightMul (h.integral N a⁻¹) z := by rw [action, dif_pos m]; rfl

theorem action_frobenius {p} (good : IsGoodFrobenius bad p a) (m : a ∈ V.sub) (z) :
    h.action N a (rightMul (reduced V N (a ^ 1)) (rightMul p z)) = z := by
  have : p * reduced V N a = h.integral N a := by
    rw [integral, h.cyclotomic.choose_spec.2 p a good, map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [rightMul_rightMul, pow_one, this, h.action_apply N m, rightMul_rightMul, h.integral_mul N m (inv_mem m), h.integral_eq_one N (by simp), rightMul_one]

variable [Registers G] {W : Type} [Fintype W] {C : Probe T.toSites W} {v : W → T.Place} {N}

variable (C v) in
def moved (Z : G.points.Point (Reg ι (Res B N) 1)) : G.points.Point (Reg ι (Res B N) 1) :=
  bary C.apart fun k => G.points.relabel (h.action N (T.gal (T.sheet (v k)))).toEquiv Z

theorem moved_zero : h.moved (N := N) C v 0 = 0 := (congrArg _ (funext fun _ => G.points.relabel_zero _)).trans (bary_zero _)

theorem moved_neg (pos : 0 < totalSize C.depth) : h.moved (N := N) C v (G.points.neg _) = G.points.neg _ :=
  (congrArg _ (funext fun _ => G.points.relabel_neg _)).trans (bary_const _ pos htLE_neg)

theorem mass_moved (pos : 0 < totalSize C.depth) (Z) : G.points.mass (h.moved (N := N) C v Z) = G.points.mass Z := by
  rw [moved, Generation.mass_bary _ pos, Finset.sum_congr rfl fun _ _ => congrArg _ (G.points.mass_relabel ..), ← Finset.sum_mul, sum_share pos, one_mul]

theorem shearDist_moved (Y Z) : G.points.shearDist (fun a => a) (h.moved (N := N) C v Y) (h.moved C v Z) ≤ G.points.shearDist (fun a => a) Y Z :=
  have eq (e : Reg ι (Res B N) 1 ≃+ Reg ι (Res B N) 1) :=
    G.points.shearDist_relabel e.toEquiv e.toEquiv (θ := fun a => a) (θ' := fun a => a) (fun a b => (e.map_add b a).symm) Y Z
  shearDist_bary_le _ (G.points.shearDist_nonneg ..) fun _ => (eq _).le

end IsTwist

variable [Registers G] [Nonempty ι] {I : Type} {S : Scale I} {n N : I → ℕ} {r r' l l' u x x' : I → ℝ} {β : I → G.points.Pairing} [∀ i, (β i).IsLocal]
  [len : IsLength S n] [IsLength S N] {W : I → Type} [∀ i, Fintype (W i)] {C : ∀ i, Probe T.toSites (W i)} {v : ∀ i, W i → T.Place}

theorem mul_scalar {p : I → ℕ} (small : S.Small fun i => log (p i) - n i * log 2) (E : Elements S (P := fun _ => G.points) β) (z) :
    E.map (fun i => rightMul (p i)) (E.inducedElementHom (fun i => scalar B ι (n i) (N i)) z) =
      E.inducedElementHom (fun i => scalar B ι (3 * n i) (N i)) (E.inducedElementHom (fun i (k : Ball (n i)) => ((p i * k.val : ℕ) : Ball (3 * n i))) z) := by
  have mul : S.IsAlmostHom fun i (k : Ball (n i)) => ((p i * k.val : ℕ) : Ball (3 * n i)) :=
    (isAlmostHom_smul (isAlmostHom_val _) fun i => (p i : Ball (3 * n i))).congr (close_of_eq fun _ _ => by rw [nsmul_eq_mul', Nat.cast_mul])
  have few := (mild_exp small).smallRange_of_abs_le (n := fun i (k : Ball (n i)) => (p i * k.val / 2 ^ (3 * n i) : ℕ)) fun i k => by
    grw [Int.cast_natCast, Nat.abs_cast, Nat.cast_div_le, Nat.cast_mul, val_le, ← exp_mul_log_two, div_le_iff₀ (exp_pos _), exp_sub, ← le_exp_log,
      div_mul_eq_mul_div, mul_div_assoc, ← exp_sub]
    gcongr; push_cast; linarith [show 0 ≤ n i * log 2 by positivity]
  rw [E.map_almostHomMap (isAlmostHom_scalar ..), E.inducedElementHom_comp (isAlmostHom_scalar ..) mul]
  refine DFunLike.congr_fun (E.almostHomMap_congr_of_close ((isAlmostHom _).comp (isAlmostHom_scalar ..))
    ⟨(few.map fun i j => (2 ^ (3 * n i) * j.toNat) • ((1, 0) : Reg ι (Res B (N i)) 1)).of_eq fun i k => ?_⟩) z
  rw [scalar, scalar, ZMod.val_natCast, Int.toNat_natCast, eq_sub_iff_add_eq, ← add_nsmul, Nat.div_add_mod, map_nsmul, mul_nsmul]
  exact congrArg _ (ext_fst (by simp))

namespace Settings

variable (F : Settings V bad)

variable (S N C v x x') in
structure IsRange : Prop where
  fine : ∀ i, IsFine T (F.level (N i)) (C i) (v i)
  pos : ∀ i, 0 < totalSize (C i).depth
  deep : S.Small fun i => x' i - log (totalSize (C i).depth)
  place : ∃ top e : I → ℝ, S.Small e ∧ (S.Small fun i => top i - x i) ∧ (∀ i, exp (top i) ≤ totalSize (C i).depth) ∧
    ∀ i k w, (C i).fn k w ≠ 0 → (T.prime w).Prime ∧ T.prime w ∉ bad ∧ T.gal (T.sheet w) ∈ V.sub ∧
      |log (T.prime w) - (x' i - x i)| ≤ e i ∧ (C i).fn k w ≤ exp (top i)

namespace IsRange

variable {F} (R : F.IsRange S N x x' C v)

abbrev scale := meanScale S (fun i => (C i).apart) R.pos

abbrev Model (s : ℕ) := Elements R.scale fun j => G.pairingAt ((s : ℝ) • (C j.1).depth j.2)

theorem liesOver : LiesOver S R.scale Sigma.fst := liesOver_mean ..

include R in
theorem good (i k) : IsGoodFrobenius bad (T.prime (v i k)) (T.gal (T.sheet (v i k))) ∧ T.gal (T.sheet (v i k)) ∈ V.sub :=
  have ⟨_, _, _, _, _, h⟩ := R.place
  have ⟨prime, good, mem, _⟩ := h i k _ ((R.fine i).mem k)
  ⟨⟨prime, good, T.isFrobenius _ prime⟩, mem⟩

theorem isOver {s : ℕ} (hs : 0 < s) : IsOver T.primes R.scale (fun j => T.prime (v j.1 j.2)) (fun j => (s : ℝ) • (C j.1).depth j.2)
    (fun j => x j.1) fun j => x' j.1 - x j.1 := by
  obtain ⟨top, e, he, low, -, h⟩ := R.place
  have s0 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  refine ⟨fun j => (R.good ..).1.prime, (R.liesOver.small he).mono fun j => (h _ _ _ ((R.fine _).mem _)).2.2.2.1,
    fun j => depth_pos s0 ((R.fine _).pos _), _, R.liesOver.small ((S.small_const (log s)).add low), fun j => ?_⟩
  rw [add_left_comm, add_sub_cancel, exp_add, exp_log s0, mul_smul]
  exact smul_le_smul_of_nonneg_left ((R.fine _).depth_le (R.good ..).1.prime fun w ne => (h _ _ _ ne).2.2.2.2) s0.le

include R in
theorem isCrudeSubgroup {Z : ∀ i, G.points.Point (Reg ι (Res B (N i)) 1)} (h : S.IsCrudeSubgroup₂ (P := fun _ => G.points) Z) :
    S.IsCrudeSubgroup₂ (P := fun _ => G.points) fun i => F.twist.moved (C i) (v i) (Z i) :=
  ⟨h.zero.short.arrow fun i => (F.twist.shearDist_moved (C := C i) (v := v i) ..).trans_eq' (by rw [F.twist.moved_zero]),
    h.self.short.arrow fun _ => F.twist.shearDist_moved ..,
    h.neg.short.arrow fun i => (F.twist.shearDist_moved (C := C i) (v := v i) ..).trans_eq' (by rw [F.twist.moved_neg (R.pos i)])⟩

variable (hr : ∀ i, r i ∈ Set.Icc 0 (N i * log 2)) (le : ∀ i, u i ≤ x i) (le' : ∀ i, u i ≤ x' i)
include hr le le'

theorem congruent {s : ℕ} (hs : 0 < s) (E : R.Model s) {m} (mem : m ∈ E.group fun j => F.box (N j.1) (r j.1) (x' j.1) (u j.1)) :
    E.map (fun j => rightMul (reduced V _ (T.gal (T.sheet (v j.1 j.2)) ^ 1))) m ∈ E.group fun j => F.box (N j.1) (r j.1) (x j.1) (u j.1) :=
  have ⟨_, _, he, low, total, h⟩ := R.place
  have := B.unit_pos
  F.congruent hr le le' R.fine (j := fun _ => 1) (fun _ => one_pos) he (by simpa only [pow_one, Nat.cast_one, one_mul] using h) low
    (fun i => (total i).trans (le_mul_of_one_le_left (R.pos i).le (le_add_of_nonneg_right (by positivity)))) (Nat.cast_pos.2 hs) E mem

theorem mem_moved {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [S.Moderate A] {c : ∀ i, G.points.Point (A i)}
    (sharp : S.IsSharp (P := fun _ => G.points) c) (low : IsLow S c x') {θ : ∀ i, A i → Reg ι (Res B (N i)) 1} (hθ : S.IsAlmostHom θ)
    (each : ∀ E : R.Model 1, ∀ z ∈ E.group fun j => c j.1, E.map (fun j => rightMul (T.prime (v j.1 j.2))) (E.inducedElementHom (fun j => θ j.1) z) ∈
      E.group fun j => F.box (N j.1) (r j.1) (x' j.1) (u j.1))
    (E : Elements S (P := fun _ => G.points) β) :
    ∀ z ∈ E.group c, E.inducedElementHom θ z ∈ E.group fun i => F.twist.moved (C i) (v i) (F.box (N i) (r i) (x i) (u i)) := by
  have one (P : Points) i (z : P.Point (Reg ι (Res B (N i)) 1)) : datum P 1 false z = z := by simp [datum]
  have crude := (F.sharp S hr le).1.pull _ R.liesOver.small
  have := Poles.generate (fun i => (C i).apart) R.pos one_pos
    (z := fun i k => G.points.relabel (F.twist.action (N i) (T.gal (T.sheet (v i k)))).toEquiv (F.box (N i) (r i) (x i) (u i)))
    (crude.relabel _) (by simp only [one G.points]; exact R.isCrudeSubgroup (F.sharp S hr le).1) sharp low R.deep hθ (fun E z m =>
      (E.group_relabel crude.self _).ge ⟨_, R.congruent hr le le' one_pos E (each E z m), by
        rw [← E.comp_map]; exact E.map_map_eq_self (fun j => F.twist.action_frobenius _ (R.good ..).1 (R.good ..).2) _⟩) E
  simp only [one G.points] at this
  exact this

include R in
theorem box_le_moved (hr' : ∀ i, r' i ∈ Set.Icc 0 (N i * log 2)) (eq : ∀ i, r' i + (x' i - x i) = r i) (E : Elements S (P := fun _ => G.points) β) :
    (E.group fun i => F.box (N i) (r' i) (x' i) (u i)) ≤ E.group fun i => F.twist.moved (C i) (v i) (F.box (N i) (r i) (x i) (u i)) := fun z m => by
  have := R.liesOver.length N
  rw [← E.inducedElementHom_id z]
  refine R.mem_moved hr le le' (F.sharp S hr' le') (F.isLow S hr' le') isAlmostHom_id (fun E z m => ?_) E z m
  rw [E.inducedElementHom_id]
  exact F.mul_mem (fun j : Σ i, W i => hr' j.1) (fun j => le' j.1) E (r' := fun j => r j.1) (p := fun j => T.prime (v j.1 j.2))
    ((R.isOver one_pos).near.mono fun j => le_abs.2 (.inl (by linarith [eq j.1]))) m

end IsRange

variable (room : ∀ i, HasRoom V (n i) (N i) (r i)) (l0 : ∀ i, 0 ≤ l i) (ll : ∀ i, l i ≤ l' i) (ln : ∀ i, l' i ≤ n i * log 2) (𝔞 : Ideals G T.primes)
include room l0 ll ln

variable {F} in
theorem IsRange.ideal_le_moved (R : F.IsRange S N (fun i => u i + l i) (fun i => u i + l' i) C v) (E : Elements S (P := fun _ => G.points) β) :
    ∀ z ∈ E.group fun i => 𝔞.ideal (n i) (u i) (l i), E.inducedElementHom (fun i => scalar B ι (n i) (N i)) z ∈
      E.group fun i => F.twist.moved (C i) (v i) (F.box (N i) (r i) (u i + l i) (u i)) := by
  have three : IsLength S fun i => 3 * n i := inferInstance
  have up : S.Small fun i => u i + l i - (u i + l' i) := small_of_nonpos (by simpa using ll)
  obtain ⟨sharp, -, low⟩ := 𝔞.ideal_box u len.1 fun i => ⟨l0 i, (ll i).trans (ln i)⟩
  obtain ⟨sa, -, la⟩ := 𝔞.ideal_box (S := S) (n := fun i => 3 * n i) u (l := l) three.1 fun i => ⟨l0 i, by push_cast; linarith [l0 i, ll i, ln i]⟩
  obtain ⟨sb, -, lb⟩ := 𝔞.ideal_box (S := S) (n := fun i => 3 * n i) (fun i => u i + l i) (l := fun i => l' i - l i) three.1
    fun i => ⟨sub_nonneg.2 (ll i), by push_cast; linarith [l0 i, ll i, ln i]⟩
  refine R.mem_moved (fun i => (room i).mem) (fun i => le_add_of_nonneg_right (l0 i)) (fun i => le_add_of_nonneg_right ((l0 i).trans (ll i)))
    sharp (IsLow.mono low up) (isAlmostHom_scalar ..) (fun E z m => ?_) E
  have := R.liesOver.length N; have := R.liesOver.length n
  have ov := R.isOver one_pos
  simp only [add_sub_add_left_eq_sub] at ov
  rw [mul_scalar (ov.near.mono fun j => le_abs.2 (.inl (by linarith [l0 j.1, ln j.1])))]
  refine F.ideal_le (l := fun j : Σ i, W i => l' j.1) (u := fun j => u j.1) (fun j => room j.1) (fun j => ⟨(l0 _).trans (ll _), ln _⟩) 𝔞 E _ ?_
  have good := IsLow.sum_pair (IsLow.mono la up) (IsLow.mono lb (small_of_nonpos (by simp))) sa.1.bounded_norm_sq sb.1.bounded_norm_sq
    (fun i => (C i).apart) (fun i => (R.fine i).pos) R.pos R.deep
  simpa only [add_sub_cancel] using 𝔞.ideal_mul (a := fun j => u j.1) this.1 (fun j => l0 j.1) (fun j => sub_nonneg.2 (ll j.1)) (fun j => by linarith [ln j.1]) ov
    (Small.mean_of_sum (by simpa only [Nat.cast_one, one_smul] using good)
      (small_of_nonpos fun _ => neg_nonpos.2 (sub_nonneg.2 (Points.Pairing.inner_le_pair ..)))) E z m

variable (S u) in
theorem exists_between {𝒱 : Set T.Place} (band : IsBoundedBelowRealPlaces T 𝒱) (hr' : ∀ i, r' i ∈ Set.Icc 0 (N i * log 2)) (eq : ∀ i, r' i + l' i = r i + l i) :
    ∃ Y : ∀ i, G.points.Point (Reg ι (Res B (N i)) 1), S.IsCrudeSubgroup₂ (P := fun _ => G.points) Y ∧
      (∀ E : Elements S fun i => G.pairingAt (exp (u i + l i) • T.depth 𝒱), E.group Y = E.group fun i => F.box (N i) (r i) (u i + l i) (u i)) ∧
      ∀ {β : I → G.points.Pairing} [∀ i, (β i).IsLocal] (E : Elements S (P := fun _ => G.points) β),
        (E.group fun i => F.box (N i) (r' i) (u i + l' i) (u i)) ≤ E.group Y ∧
        ∀ z ∈ E.group fun i => 𝔞.ideal (n i) (u i) (l i), E.inducedElementHom (fun i => scalar B ι (n i) (N i)) z ∈ E.group Y := by
  obtain ⟨c, probes⟩ := band.exists_points_concentrated_near (isOpen_sub V) F.twist.complex bad
  obtain ⟨e, value⟩ := isMarkValue_bary G (Fintype.card (ι × ι))
  let L i := F.rate * (N i + 1)
  have two i : 2 ≤ L i := F.two_le.trans (le_mul_of_one_le_right (zero_le_two.trans F.two_le) (by simp))
  have big i : L i ≤ L i ^ (e + 1) := le_self_pow₀ (one_le_two.trans (two i)) e.succ_ne_zero
  choose W _ C v place same using fun i => probes (N := F.level (N i)) ((two i).trans (big i)) (fun _ m => (V.of_mem m).1)
    ((F.discr_le _).trans (big i)) (F.twist.ramified _) (u i + l i + 4 * F.far (N i))
  obtain ⟨y, sy, y0, hy⟩ := ((((F.small_log S N).const_mul (e + 1 : ℕ)).const_mul |c|).max (S.small_const (2 * c))).exists_nonneg
  have start i : c * log (L i ^ (e + 1)) ≤ y i := (le_of_max_le_left (hy i)).trans' <| by
    rw [log_pow]; have := log_nonneg (one_le_two.trans (two i)); gcongr; exact le_abs_self c
  have from' {k : I → ℝ} (le : ∀ i, l i ≤ k i) i : c * log (L i ^ (e + 1)) ≤ y i + (k i - l i) := by linarith [start i, le i]
  have range {k : I → ℝ} (le : ∀ i, l i ≤ k i) : F.IsRange S N (fun i => u i + l i) (fun i => u i + k i)
      (fun i => C i (y i + (k i - l i))) fun i => v i (y i + (k i - l i)) := by
    choose fine total each using fun i => place i _ (from' le i)
    have pos i := (exp_pos _).trans_le (total i)
    refine ⟨fine, pos, (S.small_const c).mono fun i => by linarith [(le_log_iff_exp_le (pos i)).2 (total i), y0 i, F.far_pos (N i)],
      fun i => u i + l i + 4 * F.far (N i) + c, _, sy.add (S.small_const c), (((F.small_far S N).const_mul 4).add (S.small_const c)).mono fun i => by linarith,
      fun i => (exp_le_exp.2 (by linarith [le_of_max_le_right (hy i), le i])).trans (total i), fun i k w ne => ?_⟩
    have ⟨prime, good, mem, near, top⟩ := each i k w ne
    exact ⟨prime, good, mem, abs_le.2 (by constructor <;> linarith [abs_le.1 near, y0 i]), top⟩
  have hr i := (room i).mem
  have le i : u i ≤ u i + l i := le_add_of_nonneg_right (l0 i)
  have crude := (F.sharp S hr le).1
  have low := range fun _ => le_rfl
  have := low.isCrudeSubgroup crude; have := (range ll).isCrudeSubgroup crude
  refine ⟨_, this, fun E => ?_, fun E => ⟨(range ll).box_le_moved hr le (fun i => by linarith [l0 i, ll i]) hr' (fun i => by linarith [eq i]) E,
    (range ll).ideal_le_moved room l0 ll ln 𝔞 E⟩⟩
  rw [E.eq_of_le_of_dim_le (low.box_le_moved hr le le hr (by simp) E) (by simp only [E.dim_group, F.twist.mass_moved (low.pos _), le_rfl])]
  refine E.group_eq_of_short_disagreement _ _ <| (S.short_const c).mono (fun _ => Points.Pairing.inducedDist_nonneg ..) fun i =>
    same i (fun γ => (F.twist.action (N i) γ).toEquiv) (fun a ha b hb => Equiv.ext fun z => ?_) (fun a m => Equiv.ext fun z => ?_) _ ?_
      _ (from' ll i) _ (from' (fun _ => le_rfl) i) _ (by linarith [F.far_pos (N i)])
  · change F.twist.action _ _ z = F.twist.action _ a (F.twist.action _ b z)
    simp only [F.twist.action_apply _ ha, F.twist.action_apply _ hb, F.twist.action_apply _ (V.sub.mul_mem ha hb), rightMul_rightMul,
      F.twist.integral_mul _ (inv_mem hb) (inv_mem ha), mul_inv_rev]
  · change F.twist.action _ _ z = z
    rw [F.twist.action_apply _ (V.of_mem m).1, F.twist.integral_eq_one _ (inv_mem (F.level_le _ m)), rightMul_one]
  have far : (Pt.central (u i) : Pt K).u + F.far (N i) ≤ (Pt.central (u i + l i + 3 * F.far (N i)) : Pt K).u := by simp; linarith [l0 i, F.far_pos (N i)]
  unfold box boxAt
  refine (value _ (two i) (F.card_le _) ((F.setting (N i)).balanced far).1 ((le_exp_log _).trans (exp_le_exp.2 ?_)) _ _).mono
    (pow_le_pow_right₀ (one_le_two.trans (two i)) e.le_succ)
  have : _ - (u i + l i + 3 * F.far (N i)) ≤ F.far (N i) := (abs_le.1 ((F.setting (N i)).total far)).2
  exact (sub_le_iff_le_add.1 this).trans (by linarith)

end Settings

end FontaineMazurTheory.Local.Infinity.Poles
