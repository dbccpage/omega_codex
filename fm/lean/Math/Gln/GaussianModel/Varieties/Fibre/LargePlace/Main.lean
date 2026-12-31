import Gln.GaussianModel.Varieties.Fibre.LargePlace.SmoothedGraph

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent Contract ClassSpace Jets

theorem sum_smul_eq_zero {B Γ : Type*} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Group Γ] [Fintype Γ] (φ : Γ →* B →ₐ[ℝ] B) (c : Γ → ℝ) {w : B} (fix : ∀ σ, φ σ w = w)
    {u : Γ → B} (nil : ∀ σ, IsNilpotent (u σ - 1)) (h : ∀ y, ∑ σ, c σ • (w * u σ * φ σ y) = 0) (y) : ∑ σ, c σ • φ σ (w * y) = 0 := by
  let ρ := Representation.asAlgebraHom (AlgHom.toEnd.comp φ)
  let a : MonoidAlgebra ℝ Γ := ∑ σ, .single σ (c σ)
  have val (y : B) : ρ a y = ∑ σ, c σ • φ σ y := by simp [ρ, a]
  have : IsNoetherianRing B := isNoetherian_of_tower ℝ inferInstance
  obtain ⟨e, idem, eq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (.span {a})
  obtain ⟨⟨b, left⟩, d, right⟩ := Ideal.mem_span_singleton'.1 (eq.ge (Ideal.mem_span_singleton_self e)), Ideal.mem_span_singleton'.1 (eq.le (Ideal.mem_span_singleton_self a))
  let F (n : ℕ) := ((nilradical B ^ n).restrictScalars ℝ).map (LinearMap.mulLeft ℝ w)
  have stay (σ) {n : ℕ} {x} (m : x ∈ nilradical B ^ n) : φ σ x ∈ nilradical B ^ n := ((Ideal.map_pow ..).trans_le
    (Ideal.pow_right_mono (I := (nilradical B).map (φ σ)) (J := nilradical B) (Ideal.map_le_iff_le_comap.2 fun _ m => IsNilpotent.map m (φ σ)) n)) (Ideal.mem_map_of_mem (φ σ) m)
  have move (σ n) : ∀ x ∈ F n, φ σ x ∈ F n := Set.forall_mem_image.2 fun x m => ⟨φ σ x, stay σ m, by simp [fix]⟩
  have (n : ℕ) : ∃ x ∈ F n, ρ a x = ρ a (w * y) := n.rec ⟨_, ⟨y, by simp, rfl⟩, rfl⟩ fun n ⟨_, ⟨x, m, k⟩, z⟩ => by
    have : ρ a (w * x) ∈ F (n + 1) := by
      rw [← sub_zero (ρ a _), ← h x, val, ← sum_sub_distrib]
      refine sum_mem fun σ _ => Set.mem_of_eq_of_mem ?_ ((F _).smul_mem (-c σ) ⟨_, (pow_succ (nilradical B) n).ge (Ideal.mul_mem_mul (stay σ m) (nil σ)), rfl⟩)
      simp only [LinearMap.mulLeft_apply, Algebra.smul_def, map_mul, fix, map_neg]; ring
    refine ⟨ρ b (ρ a (w * x)), b.induction_linear (by simp) (fun _ _ p q => by simpa using add_mem p q) fun σ r => by simpa [ρ] using (F _).smul_mem r (move σ _ _ this), ?_⟩
    rw [← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul, mul_assoc, left, ← right, mul_assoc, idem, right, ← z, ← k]; rfl
  obtain ⟨n, zero⟩ := IsNoetherianRing.isNilpotent_nilradical B
  simpa [F, zero, ← val, eq_comm, -map_mul] using this n

variable {A R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R]

theorem Seq.twist {S : Blocks} {X : Variety A} [e : Embedded X S] {E F G : X.Mod} (s : Seq E F G) {g} (c : g ∈ e.cone) : Seq (E.twist g) (F.twist g) (G.twist g) :=
  (gentle_twist c).seq s

theorem exists_isoOn_top {X : Variety A} {J : Ideal X.A} [X.Homog J] (top : J = ⊤) (g h) : ∃ f : ((X.O.sub J).twist g).twist h ⟶ (X.O.twist g).twist h, X.IsoOn .univ f.hom :=
  ⟨Mod.twistMap (Mod.twistMap (X.O.incl J) g) h, .of_bijective ⟨Subtype.val_injective, fun f => ⟨⟨f, top.ge trivial⟩, rfl⟩⟩⟩

theorem Gauge.near {I : Type} {S : Blocks} {X : Variety A} [e : Embedded X S] [Base X] {p u a μ} {W : I → ℝ} {l : Filter I} {w : List ℕ}
    (s : Scaled p u) (H : Gauge (X := X) p (fun i => W i * S.vol (u i ·) ^ w.length) μ l) (r : Roomy X a) (big : ∀ d ∈ w, 2 * a ≤ d) {E : I → X.Mod} (b : Big p W E)
    {f g : I → S.ι → ℕ} {c : ℕ} (le : ∀ i, f i ⊔ g i ≤ c • u i) (near : ∀ k, Tendsto (fun i => ((f i k - g i k) / p i : ℝ)) l (𝓝 0)) (pos : ∀ i, 0 < p i) :
    μ (fun i => (jetsOf X (u i) a w).obj ((E i).twist (e.unit (f i)))) = μ fun i => (jetsOf X (u i) a w).obj ((E i).twist (e.unit (g i))) := by
  have slow {f : I → S.ι → ℕ} (l : ∀ i, f i ≤ c • u i) : Slow p (e.unit <| f ·) := have ⟨d, h⟩ := s.ge
    ⟨c * d, fun i => ⟨_, rfl, fun k => (l i k).trans ((Nat.mul_le_mul_left c (h i k)).trans (mul_assoc ..).ge)⟩⟩
  have up {f g : I → S.ι → ℕ} (le : ∀ i, f i ⊔ g i ≤ c • u i) (near : ∀ k, Tendsto (fun i => ((g i k - f i k) / p i : ℝ)) l (𝓝 0)) :=
    H.twist s r big (b.twist (slow (le_sup_left.trans <| le ·))) (h := g - f) (slow fun i => tsub_le_self.trans (le_sup_right.trans (le i))) fun n => eventually_all.2 fun k =>
      (((near k).const_mul (n : ℝ)).eventually_le_const (u := 1) (by simp)).mono fun i h => by
        rw [mul_div_assoc', div_le_one (mod_cast pos i), mul_sub, sub_le_iff_le_add] at h
        exact (Nat.mul_sub ..).trans_le (Nat.sub_le_of_le_add (mod_cast h))
  have one := up le (by simpa [← neg_div] using (near · |>.neg)); have two := up (fun i => (sup_comm ..).trans_le (le i)) near
  simp only [Fibre.twist_twist, ← e.unit_plus] at one two
  refine one.symm.trans (.trans ?_ two); congr! 5; ext; simp; omega

variable {P : Factor} {m : ℕ} {X : Variety A} [e : Embedded X (P.power m)] [base : Base X] (Z : Variety Qbar) [e' : Embedded Z (P.power m)] [Z.IsSmooth]
  {G : Local A} {V : Primes G} (s : Residue R V) {L : Layout ((P.power m).prod (P.power m)) G} {N : G.I → ℕ} {τ : ℝ} {a o i : ℕ} (b : ℕ) (hu : L.u = (N · • 1))
  (large : Tendsto N G.filter atTop) (ratio : Tendsto (fun j : V.I => (V.p j / N j.1 : ℝ)) V.filter (𝓝 τ)) (scaled : Scaled V.p (L.u ·.1)) (hτ : τ ∈ Set.Ioc 0 1)
  (roomy : TwistLargeForKernels (X.prod X) (a + i + o)) (wide : Wide X o) (gen : General A ((P.power m).prod (P.power m))) [NeZero m] {𝒩 : Ultrafilter ℕ} (lim : Tendsto N G.filter 𝒩)

variable (X L τ a o i 𝒩) in
def Residue.Gives (σ : Equiv.Perm (Fin m)) (D : List ℕ →₀ ℝ) (r : ℝ →₀ ℝ) (y : ClassSpace (Z.prod Z) R) : Prop := ∀ {T : Probe R (X.prod X)} {x}, T.Measures _ x → (∀ k, T.start k ≤ b) → ∀ (U : T.Raised V L) (j : Fin m → Fin (i + 1)),
  Finsupp.linearCombination ℝ (L.meet _ (regular s.χ) (U.module s.pair.left s.χ (b + (a + i + o) : ℕ)) (b + (a + i + o))) (Ord.jets 𝒩 1 D (Ord.graph X σ (τ * j ·) r)) =
    x ⬝ twist (e'.two.unit (Sum.elim (i - j ·) 0)) y

include hu large ratio scaled hτ roomy wide gen lim

set_option maxHeartbeats 400000 in
theorem Residue.exists_single (σ) {w : List ℕ} (letters : ∀ d ∈ w, 2 * (a + i + o) ≤ d) (ne : w ≠ []) {c : ℝ} (hc : c ∈ Set.Ioc 0 1) :
    ∃ y, Carried ((Map.id Z).pair (e'.permute σ⁻¹)) y (c ^ (m * P.d) / (m * P.d).factorial * τ ^ (m * P.d)) ∧ s.Gives X Z L τ a o i b 𝒩 σ (.single w 1) (.single c 1) y := by
  have unit (i k) : L.u i k = N i := by simp [hu]
  have inf (i : G.I) : ⨅ k, L.u i k = N i := by simp [unit]
  have pos (i : G.I) : 0 < N i := unit i (.inl 0) ▸ L.pos ..
  have seq {c : ℝ} (l : c ≤ 1) (j : V.I) := wide.nice (t := ⌈c * N j.1⌉₊) (v := o • L.u j.1) σ (pos j.1) (Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) l)) (by simp [unit])
  have line := big_line (X := X.prod X) (c := o) scaled fun j => e.two.unit_times .. ▸ (wide σ _ (pos j.1) 0 (Nat.zero_le _) _ (by simp [unit])).1
  simp only [← e.two.unit_times] at line
  let v (j : V.I) := (a + i) • L.u j.1 - V.p j • Sum.elim (fun _ => i) 0
  have slow : Slow V.p (e.two.unit <| v ·) := have ⟨d, h⟩ := scaled.ge
    ⟨(a + i) * d, fun j => ⟨_, rfl, fun k => (Nat.sub_le ..).trans ((Nat.mul_le_mul_left _ (h j k)).trans (mul_assoc ..).ge)⟩⟩
  have big := (line.seq (seq hc.2)).2.twist slow
  simp only [Fibre.twist_twist] at big
  obtain ⟨y, carried, val⟩ := s.exists_carried Z (b := b) hu large ratio scaled roomy letters hc big
  refine ⟨(∏ _ : Fin m ⊕ Fin m, P.d.factorial : ℝ) ^ w.length • y, by convert carried.smul _ using 1; simp [div_pow]; field_simp, fun {T x} meas start U j => ?_⟩
  have gauge := s.gauge L meas (Residue.slow scaled start) (0 :: w)
  simp only [List.length_cons, pow_succ'] at gauge
  let t : Fin m ⊕ Fin m → ℕ := Sum.elim (i - j ·) 0
  have le (n k) : ⌈τ * j k * (n : ℕ)⌉₊ ≤ i * n := Nat.ceil_le.2 (by push_cast; gcongr; exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hτ.2).trans (mod_cast (j k).is_le))
  have meet {c : ℝ} (l : c ≤ 1) := s.meet_jets meas U scaled start hu lim pos roomy.1 (fun n => wide.models (b := a + i + o) (u := L.u n)
    (v := ((a + i) • L.u n - Sum.elim (⌈τ * j · * N n⌉₊) 0) + o • L.u n) gen σ l (τ * j ·) ((inf n).symm ▸ pos n) (by simp [unit])
    (by ext (k | k) <;> have := le (N n) k <;> simp [unit, add_mul]; omega)) rfl letters
  have near {c : ℝ} (l : c ≤ 1) := gauge.near scaled roomy.1 letters (line.seq (seq l)).1 (f := fun n => (a + i) • L.u n.1 - Sum.elim (⌈τ * j · * N n.1⌉₊) 0)
    (g := fun n => V.p n • t + v n) (c := a + i) (fun n => sup_le tsub_le_self fun k => by
      have := scaled.le n k
      obtain k | k := k <;> simp [v, t]
      have := Nat.mul_le_mul_left (V.p n) (i.sub_le (j k)); have : V.p n * i ≤ (a + i) * L.u n.1 (.inl k) := by nlinarith
      omega) (Sum.rec (fun k => by
      have := ((ratio.mul_const (j k : ℝ)).sub ((tendsto_nat_ceil_mul_div_atTop (mul_nonneg hτ.1.le (j k).1.cast_nonneg)).comp
        (tendsto_natCast_atTop_atTop.comp (large.comp V.tendsto)))).div ratio hτ.1.ne'
      rw [sub_self, zero_div] at this
      refine this.congr fun n => ?_
      have := unit _ _ ▸ scaled.le n (.inl k); have p := pos n.1
      simp [v, t, unit]
      rw [Nat.cast_sub (by nlinarith [le (N n.1) k]), Nat.cast_sub (j k).is_le, Nat.cast_sub (by nlinarith)]
      push_cast; field_simp; ring) fun k => by simp [v, t]) (V.prime · |>.pos)
  have far : Slow V.p fun n => e.two.unit (V.p n • t + v n) := by simpa only [e.two.unit_plus, e.two.unit_times] using (slow_prime t).add slow
  have sums := gauge.sums.jets scaled roomy.1 letters
  have add := sums (line.twist far) fun n => (seq hc.2 n).twist (far.cone n)
  have zero := sums.congr ((line.seq (seq zero_le_one)).1.twist far) (line.twist far) fun _ => exists_isoOn_top (by simp) ..
  have tw := (s.power L (0 :: w)).jets_twist (Z.prod Z) big scaled roomy ne letters (funext fun _ => (card_power ..).trans (pow_succ' ..)) ((scaled.slow _).smul b) t
  have one (c : ℝ) (n) : (X.prod X).O.sub (e.graph 1 σ ^ ⌈c * (⨅ k, L.u n k : ℕ)⌉₊) = (X.prod X).O.sub (e.graph 1 σ ^ ⌈c * N n⌉₊) := by rw [inf]
  simp only [Fibre.twist_twist, one, e.two.unit_plus, e.two.unit_times (V.p _), add_assoc (G := (X.prod X).G)] at meet near add zero tw
  simp only [Ord.jets, Ord.graph, Finsupp.linearCombination_single, one_smul, map_sub]
  rw [meet zero_le_one, meet hc.2, near zero_le_one, near hc.2, zero, add, ← sub_mul, add_sub_cancel_left, Residue.value, tw, cap_twist, map_smul, map_smul, mul_comm,
    dot_def, mul_twist, ← twist_mul, ← dot_def, ← val, Residue.value, twist_cap]
  exact congrArg₂ (· ^ w.length * ·) (prod_congr rfl (Sum.rec (fun _ _ => rfl) fun _ _ => rfl)) rfl

theorem Residue.exists_gives (σ) {D r} (hD : Ord.IsMeanOfLongWords (2 * (a + i + o) + 1) D) (hr : Ord.Thins (m * P.d) r) :
    ∃ y, Carried ((Map.id Z).pair (e'.permute σ⁻¹)) y (τ ^ (m * P.d)) ∧ s.Gives X Z L τ a o i b 𝒩 σ D r y := by
  choose! y carried val using fun w (hw : w ∈ D.support) c (hc : c ∈ r.support) => s.exists_single Z b hu large ratio scaled hτ roomy wide gen lim σ
    (Nat.le_of_succ_le <| hD.letters w hw · ·) (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt (hD.long w hw))) (hr.mem c hc)
  refine ⟨∑ w ∈ D.support, D w • ∑ c ∈ r.support, r c • y w c, ?_, fun meas start U j => ?_⟩
  · convert Carried.sum fun w hw => (Carried.sum fun c hc => (carried w hw c hc).smul (r c)).smul (D w)
    simp only [← mul_assoc, mul_div_assoc', ← sum_mul, ← sum_div]
    rw [show ∑ i ∈ D.support, D i = _ from hD.sum, show ∑ i ∈ r.support, r i * i ^ (m * P.d) = _ from hr.sum]; field_simp
  conv_lhs => rw [← D.sum_single, ← r.sum_single]
  simp only [Finsupp.sum, ← Finsupp.smul_single_one _ (D _), ← Finsupp.smul_single_one _ (r _), Ord.jets, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum]
  exact sum_comm.trans (sum_congr rfl fun w hw => sum_congr rfl fun c hc => (smul_comm ..).trans congr(_ • _ • $(val w hw c hc meas start U j)))

end GaussianVarieties.Fibre
