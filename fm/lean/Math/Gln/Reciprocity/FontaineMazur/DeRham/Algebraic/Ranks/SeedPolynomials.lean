import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Boxes.TraceAtPrimePowers
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Ranks.Defs

noncomputable section

open Function Set Real FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open scoped Pointwise Polynomial

namespace FontaineMazurTheory.DeRham.Algebraic

structure Seeds (R : Rep) (k C n : ℕ) (Λ : ℝ) where
  (m D β : ℕ)
  (J Q : ℝ)
  (Ψ Ψ' : Set (ZMod (R.ℓ ^ n)))
  A : Type
  [ring : CommRing A]
  θ : A → ZMod (R.ℓ ^ n)
  κ : A →+* ℤ[X]
  ev : (Fin m → A) →+ ZMod (R.ℓ ^ n)
  (V V' : Set (Fin m → A))
  F : ℕ → Ideal ℤ[X]
  stable : IsStable R C Λ J (R.trace · 1) Ψ
  stable' : IsStable R C Λ J (R.trace · 1) Ψ'
  le_Q : (n : ℝ) ^ C ≤ Q
  log_le : log Q ≤ Λ
  D_le : D ≤ Λ
  pow_le : n ^ k ≤ 2 ^ β
  n_le : n ≤ Λ * (m * β)
  J_le : C * J * log Q ≤ D * (m * β)
  rank_le : m * D ≤ n / Λ ^ C
  doubling : Doubling (n / Λ ^ C) V
  doubling' : Doubling (n / Λ ^ C) V'
  injOn : V'.InjOn ev
  mapsTo : V.MapsTo ev Ψ
  ker : ∃ K : Finset (Fin m → A), log K.card ≤ n / Λ ^ C ∧ ∀ v ∈ V - V, (∀ i, κ (v i) = 0) → v ∈ K
  ev_smul : ∀ (g : A) f, ev (g • f) = θ g * ev f
  onto : ∀ f : Fin m → ℤ[X], (∀ i, f i ∈ polyBox D β) → ∃ v ∈ V, ∀ i, κ (v i) = f i
  multiplier : ∀ f ∈ polyBox D (8 * β), ∃ g, κ g = f ∧ g • V ⊆ V' ∧ θ g • Ψ ⊆ Ψ'
  denominator : ∀ p ∈ window 1 Q, ∀ f ∈ V' - V', R.trMod n (R.frob p)⁻¹ * ev f ∈ Ψ' - Ψ' → ∀ i, κ (f i) ∈ F p

attribute [instance] Seeds.ring

namespace Seeds

section

variable {R : Rep} {k C n : ℕ} {Λ : ℝ} (c : Seeds R k C n Λ) (N : ℕ)

abbrev Residues : Type := Fin c.m → Fin c.D → ZMod N

def lift (a : c.Residues N) : Fin c.m → c.A :=
  Classical.epsilon fun v => v ∈ c.V ∧ ∀ x, c.κ (v x) = Polynomial.ofFn c.D fun y => ((a x y).val : ℤ)

def modulo (I : Ideal ℤ[X]) : (Fin c.m → c.A) →+ Fin c.m → ℤ[X] ⧸ I :=
  ((Ideal.Quotient.mk I).comp c.κ).toAddMonoidHom.compLeft _

theorem mem_ker_modulo {I v} : v ∈ (c.modulo I).ker ↔ ∀ x, c.κ (v x) ∈ I := by
  simp [modulo, funext_iff, Ideal.Quotient.eq_zero_iff_mem]

end

variable {R : Rep} {k : ℕ} {s : Setting R}

section

variable {i : ℕ} (c : Seeds R k (s.C i) (s.n i) (s.Λ i)) {N : ℕ} [NeZero N]

theorem X₁_le : s.X₁ i ≤ c.Q := le_trans (by nlinarith [s.one_le_X₁ i]) ((s.sq_X₁_le i).trans c.le_Q)

theorem Q_pos : 0 < c.Q := (s.X₁_pos i).trans_le c.X₁_le

theorem one_le_log : 1 ≤ log c.Q := by
  rw [le_log_iff_exp_le c.Q_pos]; linarith [c.X₁_le, s.four_le_X₁ i, exp_one_lt_d9]

theorem J_pos : 0 < c.J := (div_pos (by linarith [s.one_le_n i]) (s.Λ_pos i)).trans_le c.stable.div_le

theorem size_pos : 0 < c.D * (c.m * c.β) := by
  have := c.J_pos
  have := c.one_le_log
  have : 0 < s.C i := by have := s.le_C' i; omega
  exact_mod_cast lt_of_lt_of_le (a := (0 : ℝ)) (by positivity) c.J_le

theorem D_pos : 0 < c.D := Nat.pos_of_mul_pos_right c.size_pos

theorem unit_pos : (0 : ℝ) < c.m * c.β := mod_cast Nat.pos_of_mul_pos_left c.size_pos

theorem one_mem : 1 ∈ polyBox c.D (8 * c.β) :=
  ⟨by simpa using c.D_pos, fun i => by rw [Polynomial.coeff_one]; split_ifs <;> simp [one_le_pow₀]⟩

theorem lift_spec (le : N ≤ 2 ^ c.β) (a : c.Residues N) :
    c.lift N a ∈ c.V ∧ ∀ x, c.κ (c.lift N a x) = Polynomial.ofFn c.D fun y => ((a x y).val : ℤ) := by
  refine Classical.epsilon_spec (c.onto _ fun x => ⟨Polynomial.ofFn_natDegree_lt c.D_pos _, fun y => ?_⟩)
  obtain lt | ge := lt_or_ge y c.D
  · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ lt]
    exact_mod_cast (ZMod.val_le _).trans le
  · simp [Polynomial.ofFn_coeff_eq_zero_of_ge _ ge]

theorem eval_lift (le : N ≤ 2 ^ c.β) (a : c.Residues N) (y : ℤ) (x) : evalAt _ _ _ y a x = ((c.κ (c.lift N a x)).eval y : ℤ) := by
  simp [(c.lift_spec le a).2, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finset_sum]

def embed : (Fin c.m → c.A) →+ R.Sample (s.n i) := (s.line i).comp c.ev

theorem injOn_embed : c.V'.InjOn c.embed := fun x hx y hy e => c.injOn hx hy <| by
  have := congrArg (R.read _ 1 1) e
  simp [embed] at this
  linear_combination (R.r : ZMod (R.ℓ ^ s.n i))⁻¹ * this - (c.ev x - c.ev y) * R.inv_r_mul (s.n i)

def multiples (I : Ideal ℤ[X]) : Set (R.Sample (s.n i)) := c.embed '' almostInter c.V' (c.modulo I).ker

end

variable (c : ∀ i, Seeds R k (s.C i) (s.n i) (s.Λ i)) {N : ℕ → ℕ} [∀ i, NeZero (N i)] {I I' : ℕ → Ideal ℤ[X]} {Ω : ℕ → Type}

theorem approx : s.scale.IsApprox fun i => (c i).V := isApprox_of_doubling s.small_slack fun i => (c i).doubling

theorem approx' : s.scale.IsApprox fun i => (c i).V' := isApprox_of_doubling s.small_slack fun i => (c i).doubling'

theorem moderate (le : ∀ i, N i ≤ 2 ^ (c i).β) : s.scale.Moderate fun i => (c i).Residues (N i) := by
  choose g one sub _ using fun i => (c i).multiplier 1 (c i).one_mem
  refine .of_injective inferInstance (fun i a => (c i).ev (g i • (c i).lift _ a)) fun i a b e => ?_
  have spec := (c i).lift_spec (le i)
  have e := (c i).injOn (sub i (smul_mem_smul_set (spec a).1)) (sub i (smul_mem_smul_set (spec b).1)) e
  ext x y
  have := congrArg (fun v => (((c i).κ (v x)).coeff y : ZMod (N i))) e
  simpa [one, (spec _).2] using this

theorem isAlmostHom_lift (le : ∀ i, N i ≤ 2 ^ (c i).β) : s.scale.IsAlmostHom fun i => (c i).lift (N i) := by
  have spec i := (c i).lift_spec (le i)
  have w : s.scale.Within (fun i => (c i).lift (N i)) fun i => (c i).V := within_of_mem fun i a => (spec i a).1
  choose K few ker using fun i => (c i).ker
  refine ⟨⟨small_range_of_small_ker (fun i => (c i).κ.toAddMonoidHom.compLeft _) (s.small_slack.mono few)
    (fun i z hz e => ker i z hz (congrFun e)) ((approx c).sub (w.comp _) ((approx c).add (w.comp _) (w.comp _))) ?_⟩⟩
  have carry : s.scale.HasSmallRange fun i (a : (c i).Residues (N i) × (c i).Residues (N i)) x y => decide ((a.1 x y).val + (a.2 x y).val < N i) :=
    fewValues_of_mem_finite (F := fun _ => univ) (fun _ => toFinite _) ((s.small_slack.const_mul (log 2)).mono fun i => by
      grw [← (c i).rank_le]; simp; linarith) fun _ _ => trivial
  refine (carry.map fun i e x => Polynomial.ofFn (c i).D fun y => if e x y then 0 else -(N i : ℤ)).of_eq fun i a => funext fun x => ?_
  change _ = (c i).κ (_ - (_ + _))
  rw [map_sub, map_add, (spec i _).2, (spec i _).2, (spec i _).2, ← map_add, ← map_sub]
  congr 1 with y
  simp only [Pi.sub_apply, Pi.add_apply, decide_eq_true_eq]
  split_ifs with h
  · have := ZMod.val_add_of_lt h; omega
  · have := ZMod.val_add_val_of_le (not_lt.1 h); omega

theorem represents (I : ℕ → Ideal ℤ[X]) :
    s.scale.Represents (fun i => (s.M i).ofSet ((c i).multiples (I i))) fun i => (c i).multiples (I i) :=
  (((approx' c).inter (isApprox_subgroup _)).image (isAlmostHom fun i => (c i).embed)).represents

instance : s.scale.IsCrudeSubgroup₂ fun i => (s.M i).ofSet ((c i).multiples (I i)) := (represents c I).isCrudeSubgroup

theorem within_multiples {f : ∀ i, Ω i → R.Sample (s.n i)} : (s.scale.Within f fun i => (c i).multiples (I i)) ↔
    ∃ a, (s.scale.Within a fun i => (c i).V') ∧ (s.scale.Within a fun i => ((c i).modulo (I i)).ker) ∧
      s.scale.Close f fun i x => (c i).embed (a i x) := by
  simp only [multiples, (isAlmostHom fun i => (c i).embed).within_image, (approx' c).within_inter (isApprox_subgroup _), and_assoc]

theorem maps_multiples (le : ∀ i, I' i ≤ I i) :
    s.scale.Maps (fun _ x => x) (fun i => (c i).multiples (I' i)) fun i => (c i).multiples (I i) := by
  obtain ⟨a, w, w', close⟩ := (within_multiples c (I := I')).1 within_self
  exact (within_multiples c).2 ⟨a, w, w'.mono fun i v h => (c i).mem_ker_modulo.2 fun x => le i ((c i).mem_ker_modulo.1 h x), close⟩

variable {D D' : ∀ i, Digits R.ℓ (s.n i)} {e Y : ℕ → ℝ}

def inside (D' : ∀ i, Digits R.ℓ (s.n i)) (Y : ℕ → ℝ) (i : ℕ) (β : (s.M i).Pairing) (I : Ideal ℤ[X]) : ℝ :=
  β.pair ((s.M i).ofSet ((c i).multiples I)) (s.lower D' Y i)

def rank (D : ∀ i, Digits R.ℓ (s.n i)) (Y : ℕ → ℝ) (i : ℕ) (β : (s.M i).Pairing) {N : ℕ} [NeZero N] {B : Type}
    (e : (c i).Residues N → B) : ℝ := rankOn β (s.lower D Y i) (fun a => (c i).embed ((c i).lift N a)) e

variable (β : ∀ i, (s.M i).Pairing) [∀ i, (β i).IsLocal]

theorem value_inside (E : Elements s.scale β) [s.scale.IsCrudeSubgroup₂ (s.lower D' Y)] (le : ∀ i, I' i ≤ I i) :
    (E.value fun i => inside c D' Y i (β i) (I i) - inside c D' Y i (β i) (I' i)) =
      relDim E (setGroup E (fun i => (c i).multiples (I i)) ⊓ E.group (s.lower D' Y)) (setGroup E fun i => (c i).multiples (I' i)) := by
  rw [relDim, inf_right_comm, inf_of_le_right (E.group_mono ((represents c I').arrow (represents c I) isAlmostHom_id (maps_multiples c le))),
    (represents c I).isSharp.dim_inf, (represents c I').isSharp.dim_inf, Ruler.value_sub]
  rfl

theorem small_corank (h : s.AreFlat D (fun i => (c i).Ψ) e) (ge : ∀ i, s.X₁ i ≤ Y i) (hY : ∀ i, Y i ≤ (c i).Q)
    (le : ∀ i, N i ≤ 2 ^ (c i).β) : s.scale.Small fun i => log (Nat.card ((c i).Residues (N i))) -
      rank c D Y i (β i) (N := N i) id - (e i + ⌈log (c i).Q⌉₊ * e i) := by
  refine small_of_elements β fun E => ?_
  have := moderate c le
  have := h.isCrudeSubgroup_lower ge
  have := h.isCrudeSubgroup_lower fun _ => le_rfl
  have rΨ := h.approx.represents (P := fun i => (s.M i).toPoints)
  have := rΨ.isCrudeSubgroup
  have hj := (isAlmostHom fun i => (c i).ev).comp (isAlmostHom_lift c le)
  have flat := h.flat E (fun i => ⌈log (c i).Q⌉₊) 2 (fun i => s.ceil_add_one_le (c i).log_le) (fun _ => le_rfl) ge
    (fun i => (ge i).trans (le_mul_of_one_le_left ((s.X₁_pos i).le.trans (ge i)) (one_le_pow₀ (s.one_le_X₁ i))))
    fun i => (hY i).trans ((s.le_pow_ceil i _).trans (le_mul_of_one_le_right (pow_pos (s.X₁_pos i) _).le (s.one_le_X₁ i)))
  have one := (relDim_le_add E _ _ _ _ (E.map s.line) fun _ _ => AddSubgroup.mem_comap.2).trans (add_le_add (h.line E) flat)
  have two := (relDim_le_relDim E ⊤ ((E.group (s.lower D Y)).comap (E.inducedElementHom fun i a => (c i).embed ((c i).lift (N i) a))) _ _
    (E.inducedElementHom fun i a => (c i).ev ((c i).lift (N i) a))
    (fun a _ => represents_neg.inducedElementHom_mem_of_represents rΨ hj (maps_of_mem fun i a _ => (c i).mapsTo ((c i).lift_spec (le i) a).1) (by simp))
    fun a _ mem => by rwa [AddSubgroup.mem_comap (f := E.map s.line), E.map_almostHomMap hj] at mem).trans one
  have value : (E.value fun i => rank c D Y i (β i) (N := N i) id) = _ :=
    value_rankOn E (s.lower D Y) ((isAlmostHom fun i => (c i).embed).comp (isAlmostHom_lift c le)) fun _ => .id _
  rw [show (E.map fun i => AddMonoidHom.id ((c i).Residues (N i))).ker = ⊥ by ext; simp] at value
  simp only [relDim, inf_bot_eq, top_inf_eq, E.dim_bot, E.dim_top, Elements.entropy] at value two
  rw [Ruler.value_sub, Ruler.value_sub, Ruler.value_add]
  linarith

theorem small_link (h : s.AreDigits D fun i => (c i).Ψ) (h' : s.AreDigits D' fun i => (c i).Ψ') (ge : ∀ i, s.X₁ i ≤ Y i)
    (le : ∀ i, N i ≤ 2 ^ (c i).β) {g : ℕ → ℤ[X]} {y : ℕ → ℤ} (anti : ∀ i, I' i ≤ I i) (mem : ∀ i, g i ∈ I i)
    (box : ∀ i, g i ∈ polyBox (c i).D (8 * (c i).β)) (dvd : ∀ i f, g i * f ∈ I' i → (N i : ℤ) ∣ f.eval (y i)) :
    s.scale.Small fun i => rank c D Y i (β i) (evalAt _ _ (N i) (y i)) - (inside c D' Y i (β i) (I i) - inside c D' Y i (β i) (I' i)) := by
  refine small_of_elements β fun E => ?_
  have := moderate c le
  have : s.scale.Moderate fun i => Fin (c i).m → ZMod (N i) :=
    this.of_injective (fun _ a x _ => a x) fun i a b e => funext fun x => congrFun₂ e x ⟨0, (c i).D_pos⟩
  have := h.isCrudeSubgroup_lower ge
  have := h'.isCrudeSubgroup_lower ge
  choose u hu sub sub' using fun i => (c i).multiplier _ (box i)
  have hj := (isAlmostHom fun i => (c i).embed).comp (isAlmostHom_lift c le)
  have hμ := (isAlmostHom fun i => (c i).embed).comp
    ((isAlmostHom_of_add (θ := fun i (v : Fin (c i).m → (c i).A) => u i • v) (by simp)).comp (isAlmostHom_lift c le))
  have large : s.scale.Within (fun i a => u i • (c i).lift (N i) a) fun i => (c i).V' :=
    within_of_mem fun i a => sub i (smul_mem_smul_set ((c i).lift_spec (le i) a).1)
  rw [Ruler.value_sub, sub_nonpos, value_inside c β E anti]
  refine (value_rankOn E (s.lower D Y) hj _).trans_le
    (relDim_le_relDim E _ _ _ _ (E.inducedElementHom fun i a => (c i).embed (u i • (c i).lift (N i) a)) (fun a ha => ⟨?_, ?_⟩) fun a _ ha => ?_)
  · refine represents_neg.inducedElementHom_mem_of_represents (represents c I) hμ ((within_multiples c).2 ⟨_, large.comp _, ?_, .rfl⟩) (by simp)
    exact within_of_mem fun i a => (c i).mem_ker_modulo.2 fun x => by simpa [hu] using (I i).mul_mem_right _ (mem i)
  · have arrow := s.arrow_lower (a := fun i => (c i).θ (u i)) ge (h'.small_carry ((h.within_of_smul_diff fun _ x => x.2).mono sub'))
    have := arrow.map_mem (fun i => DistribSMul.toAddMonoidHom _ ((c i).θ (u i))) (AddSubgroup.mem_comap.1 ha)
    rw [E.map_almostHomMap hj] at this
    simpa [embed, ev_smul, mul_smul] using this
  · rw [← E.group_subgroupPointNoise_ker]
    refine mem_group_of_within E hμ represents_neg (represents c I') (represents_subgroupPointNoise _) maps_univ (fun Ω f _ w => ?_) (by simp) ha
    obtain ⟨b, wb, wb', close⟩ := (within_multiples c).1 w
    have close : s.scale.Close _ b := ⟨small_range_of_injOn _ (fun i => (c i).injOn_embed) ((approx' c).sub (large.comp f) wb)
      (close.few.of_eq (by simp))⟩
    refine (within_ker_hom _).2 (((within_ker_hom _).1 (close.within wb')).of_factors fun i a b e => funext fun x => ?_)
    rw [(c i).eval_lift (le i), (c i).eval_lift (le i), ZMod.intCast_eq_intCast_iff_dvd_sub, ← Polynomial.eval_sub]
    exact dvd i _ (by simpa [hu, mul_sub] using (c i).mem_ker_modulo.1 ((AddMonoidHom.sub_mem_ker_iff _).2 e.symm) x)

theorem small_inside (h : s.AreFlat D' (fun i => (c i).Ψ') e) (ge : ∀ i, s.X₁ i ≤ Y i) (hY : ∀ i, Y i ≤ (c i).Q) {r : ℕ}
    (near : ∀ i, (c i).Q ≤ s.X₁ i ^ r * Y i) {p : ℕ → ℕ} (hp : ∀ i, p i ∈ window 1 (c i).Q) (v : ∀ i, (s.M i).Place (p i))
    (anti : ∀ i, I' i ≤ I i) (le : ∀ i, (c i).F (p i) ≤ I' i) : s.scale.Small fun i =>
      inside c D' Y i ((s.M i).atDepth (v i) 1) (I i) - inside c D' Y i ((s.M i).atDepth (v i) 1) (I' i) -
        ((r + 2 : ℕ) * e i + (s.gap D' i 1 (v i) + R.copies * (4 * (c i).J))) := by
  refine small_of_elements (fun i => (s.M i).atDepth (v i) 1) fun E => ?_
  have good i := s.good_of_mem (c i).X₁_le (hp i)
  have high i := s.le_pow_mul (good i) i 1
  have := h.isCrudeSubgroup_lower ge
  have := h.isCrudeSubgroup_lower fun _ => le_rfl
  have := h.isCrudeSubgroup_lower high
  have rΨ := h.approx.represents (P := fun i => (s.M i).toPoints)
  have := rΨ.isCrudeSubgroup
  let g i := ((s.M i).φ _ (v i) ^ 1)⁻¹
  have flat := h.flat E (fun _ => r + 2) (r + 2)
    (fun i => le_trans (mod_cast Nat.lt_pow_self (by simp)) (pow_le_pow_left₀ (by simp) (s.four_le i) _)) ge high
    (fun i => le_trans (by nlinarith [hY i, (mem_window.1 (hp i)).2.1, s.one_le_X₁ i, (c i).Q_pos])
      (le_mul_of_one_le_left ((s.X₁_pos i).le.trans (high i)) (one_le_pow₀ (s.one_le_X₁ i))))
    fun i => by
      have := s.X₁_pos i
      have := (c i).Q_pos
      grw [pow_one, (mem_window.1 (hp i)).2.2.le, show exp 1 ≤ s.X₁ i by linarith [exp_one_lt_d9, s.four_le_X₁ i], near]
      apply le_of_eq; ring
  have trace := (h.trace E h.approx (fun _ => le_rfl) (fun i => R.copy (g i)) fun _ => 1).trans
    (E.value_mono (g := fun i => R.copies * (4 * (c i).J)) fun i => by simp only [one_mul]; grw [s.mean_gain_le (c i).stable'])
  have one := (relDim_le_add E _ _ _ _ (E.map (s.act g)) fun _ _ => AddSubgroup.mem_comap.2).trans
    (add_le_add (h.congruent (fun _ => 1) good E).2 trace)
  rw [Ruler.value_sub, sub_nonpos, value_inside c _ E anti, Ruler.value_add, Ruler.value_add]
  refine le_trans (relDim_le_relDim E _ _ _ _ (.id _) (fun _ mem => mem.2) fun x mem read => ?_)
    ((relDim_triangle E _ _ _).trans (add_le_add flat one))
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_comap, ← E.comp_map, ← E.almostHomMap_hom_eq_map] at read
  refine mem_group_of_within E (isAlmostHom _) (represents c I) rΨ (represents c I') (maps_multiples c anti)
    (fun Ω f w w' => ?_) mem.1 read
  obtain ⟨a, wa, -, close⟩ := (within_multiples c).1 w
  refine (within_multiples c).2 ⟨a, wa, (within_both (fun i => (AddMonoidHom.mulLeft (R.trMod _ (R.frob (p i))⁻¹)).comp (c i).ev) wa
    ((((isAlmostHom _).close close.symm).within w').of_eq fun i x => ?_)).mono fun i z hz =>
      (c i).mem_ker_modulo.2 fun x => le i ((c i).denominator _ (hp i) z hz.1 hz.2 x), close⟩
  obtain ⟨t, conj⟩ := isConj_iff.1 ((s.M i).isConj (good i) (v i))
  simp only [AddMonoidHom.comp_apply, embed, s.reader_act_line_eq_trMod_mul]
  simp [g, ← conj, R.trMod_mul_comm _ t]

end Seeds

end FontaineMazurTheory.DeRham.Algebraic
