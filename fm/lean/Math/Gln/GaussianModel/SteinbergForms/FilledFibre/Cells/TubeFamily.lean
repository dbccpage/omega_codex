import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.TubeEquations
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.LeafPieces
import Gln.GaussianModel.SteinbergForms.Local.FiniteAtlas

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology Matrix SteinbergForms.Leaf.Roots SteinbergForms.Local SteinbergForms.Local.Kummer
open SteinbergForms.Leaf hiding Tame
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {n a : ℕ} [NeZero n] {S T α : Type} {Z : Set S} {v : α → S → Cl} {z : S → Shtuka Cl n} {c R : ℝ} {Y : Set (Shtuka Cl n)}

omit [NeZero n] in
theorem polyAlg_limits {A : Subalgebra Cl (S → Cl)} (h : ∀ i j, Family A Z fun s => up ((z s).entry i j)) {f} (m : f ∈ polyAlg n) :
    (fun s => toC (f (z s))) ∈ limits A Z := by
  refine (IsMap.adjoin (mapsTo_univ z Z) ?_).mem f m
  rintro _ (⟨t, rfl⟩ | ⟨p, rfl⟩)
  · simpa [Shtuka.mono] using limits.prod (t := .univ) fun j _ => limits.prod (t := .univ) fun i _ => limits.apply (h i j) (t j i)
  · simpa [Shtuka.log] using limits.log (h p.1 p.2)

theorem isMap_chart {U G ω} (k : IsChart a U G ω) (h : Moving Z v z) (m : MapsTo z Z U) : IsMap (ring (gens G)) (ring v) U Z z := by
  induction k with
  | base => exact .adjoin m (forall_mem_range.2 fun f => polyAlg_limits h.family (mem_polyAlg.2 f.2.1))
  | @cut U G _ f c _ e o _ I =>
    replace I := I fun _ i => (m i).1
    have this : G ⊆ ring (gens G) := fun g i => Algebra.subset_adjoin ⟨⟨g, i⟩, rfl⟩
    refine .adjoin m (forall_mem_range.2 fun ⟨g, i⟩ => ?_)
    obtain rfl | i := i
    swap; · exact I.mem _ (this i)
    obtain ⟨g, i, e⟩ := e
    exact limits.congr (limits.mul (limits.const (toC c)) (h.saturated.inv_mem (I.mem g (Subring.closure_le (t := (ring (gens G)).toSubring).2 this i))
      (norm_pos_iff.2 o) fun s i => by simpa [← e (m i).1] using (m i).2)) fun s i => by simp [gens, e (m i).1, div_eq_mul_inv]

variable (n) in
abbrev chartTubePiece (Z : Set S) (R : ℝ) := Z ×ˢ {z : Shtuka Cl n | ‖z.entry‖ ≤ R}

omit [NeZero n] in
theorem isMap_fst (h : Saturated Z v) (R) : IsMap (ring v) (both n v) Z (chartTubePiece n Z R) Prod.fst :=
  .adjoin (fun _ m => m.1) (forall_mem_range.2 fun a =>
    limits.of_mem (g := fun p : S × Shtuka Cl n => v a p.1) (Algebra.subset_adjoin (.inl ⟨a, rfl⟩)) fun _ m => h.le a _ m.1)

theorem family_right (l : R < 1) (i j) : Family (both n v) (chartTubePiece n Z R) fun p => up (p.2.entry i j) :=
  ⟨⟨R, l, fun p m => (norm_up _).trans_le ((entry_le ..).trans m.2)⟩,
    fun t _ e => ⟨_, Algebra.subset_adjoin (.inr ⟨_, entry_mem_polyAlg i j t, rfl⟩), by simp [e.le]⟩⟩

theorem IsSize.mul_norm {ρ} (h : IsSize (n := n) Z v ρ) {c : ℂ_[ℓ]} (p : 0 < ‖c‖) : IsSize Z v fun s z => ρ s z * ‖c‖ := fun R l ε e =>
  let ⟨_, m, k⟩ := h R l _ (div_pos e p)
  ⟨_, limits.mul m (limits.const c), fun s i => by simpa [max_mul_of_nonneg, p.ne'] using congr($(k s i) * ‖c‖)⟩

theorem IsSize.mul_pow {ρ} (h : IsSize (n := n) Z v ρ) (k : ℕ) : IsSize Z v fun s z => ρ s z * ℓ ^ k := by
  simpa [norm_p] using h.mul_norm (c := (ℓ : ℂ_[ℓ])⁻¹ ^ k) (by simpa [norm_p] using pow_pos p_pos k)

theorem isSize_base (h : Saturated Z v) {y} (k : Family (ring v) Z y) : IsSize (n := n) Z v fun s z => ‖z.base - y s‖ :=
  fun R l => isAbs_family (family_sub (Shtuka.family_base (family_right l)) ((isMap_fst h R).family k))

theorem isSize_eqn (h : Moving Z v z) (j i) : IsSize Z v fun s z' => eqn j (z s) z' i := fun R l => by
  have F := isMap_fst (n := n) h.saturated R
  have A (i j) := F.family (h.family i j)
  obtain ⟨_ | _, i⟩ := i
  · obtain ⟨c, p, b⟩ := h.le_base
    have B := Shtuka.family_base h.family
    obtain ⟨g, m, e⟩ := h.saturated.exists_norm_inv (isAbs_family B) p b
    have this (k) : (fun p => residue j (z p.1) p.2 k) ∈ families (both n v) (chartTubePiece n Z R) := sum_mem_families fun _ =>
      mul_mem_families (const_mem_families _) (sum_mem_families fun _ => mul_mem_families (adjugate_mem_families A _ _) (fn_mem (family_right l _ _)))
    refine isAbs_leg (F.family B) p (fun _ m => b _ m.1) (F.limit m) (fun _ m => e _ m.1) (.adjoin (mapsTo_id _) ?_)
      (sub_mem (this i) (mul_mem_families (const_mem_families _) (this 0)))
    rintro _ (⟨a, rfl⟩ | ⟨f, m, rfl⟩)
    exacts [F.mem _ (Algebra.subset_adjoin ⟨a, rfl⟩), polyAlg_limits (family_right l) m]
  have this {w : S × Shtuka Cl n → Shtuka Cl n} (k : ∀ i j, Family (both n v) (chartTubePiece n Z R) fun p => up ((w p).entry i j)) :
      (fun p => toC (∑ k : Fin n, (w p).log i k * j ^ k.1)) ∈ limits (both n v) (chartTubePiece n Z R) ∧
      (fun p => toC (form (.of (w p).log) j)) ∈ limits (both n v) (chartTubePiece n Z R) := by
    simp only [form, of_apply, map_sum, map_mul, Shtuka.log, ← log_up]
    exact ⟨limits.sum fun _ _ => limits.mul (limits.log (k ..)) (limits.const _),
      limits.sum fun _ _ => limits.sum fun _ _ => limits.mul (limits.mul (limits.const _) (limits.log (k ..))) (limits.const _)⟩
  exact (isAbs_norm (limits.sub (limits.mul (this A).1 (this (family_right l)).2) (limits.mul (this (family_right l)).1 (this A).2))).congr
    fun _ _ => by simp only [← map_mul, ← map_sub, norm_toC]; rfl

theorem isSize_gap {U G ω ρ b} (k : IsChart b U G ω) (h : Moving Z v z) (m : MapsTo z Z U) (g : IsGauge U (gens G) ρ) (a j) :
    IsSize Z v fun s z' => ρ (z s, gap a (z s) z' j) := fun R l => by
  have F := isMap_fst (n := n) h.saturated R
  have A (i) : Family (both n v) (chartTubePiece n Z R) fun p => gap a (z p.1) p.2 j i := (family_sub (family_right l i j) (F.family (h.family i j))).smul _
  choose Q o b using fun i => (A i).bdd
  obtain ⟨M, u, w⟩ := ((eventually_all.2 fun i => Ioo_mem_nhdsLT (o i)).and (Ioo_mem_nhdsLT one_pos)).exists
  refine IsMap.abs (φ := fun p : S × Shtuka Cl n => (z p.1, gap a (z p.1) p.2 j)) (.adjoin (fun p i => ?_) ?_) (g M w.2)
  · exact ⟨m i.1, (pi_norm_le_iff_of_nonneg w.1.le).2 fun j => (b j p i).trans (u j).1.le⟩
  · rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    exacts [F.limit ((isMap_chart k h m).mem _ (Algebra.subset_adjoin ⟨a, rfl⟩)), limits.sub (limits.apply (A j.2) _) (limits.const 1)]

def sizes (M : ℕ) (y : Roots ℂ_[ℓ]) (ρ : Eqn n → Shtuka Cl n → ℝ) : Option (Eqn n) → Shtuka Cl n → ℝ
  | none, z => ‖z.base - y‖ * ℓ ^ M
  | some i, z => ρ i z

def piece (a M : ℕ) (y : Roots ℂ_[ℓ]) (ρ : Eqn n → Shtuka Cl n → ℝ) (z : Shtuka Cl n) : Set (Shtuka Cl n) := {z' ∈ shell a z 0 | ∀ i, sizes M y ρ i z' ≤ 1}

structure Cuts (Y : Set (Shtuka Cl n)) (a : ℕ) where
  ρ : Shtuka Cl n → Eqn n → Shtuka Cl n → ℝ
  M : ℕ
  pieces {S α : Type} {Z : Set S} {v : α → S → Cl} {z y N} : M ≤ N → Moving Z v z → MapsTo z Z Y → Family (ring v) Z y →
    (∀ s ∈ Z, ‖(z s).base - y s‖ ≤ (ℓ : ℝ) ^ (-M : ℝ)) → Pieces Z v (fun s => piece a N (y s) (ρ (z s)) (z s)) fun s => sizes N (y s) (ρ (z s))
  le : ∀ᶠ C in atTop, ∀ z ∈ Y, ∀ s, ∀ z' ∈ shell a z (s + C), ∀ i, ρ z i z' ≤ (ℓ : ℝ) ^ (-s)
  mem_shell (K) : ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ Y, ∀ z' ∈ shell a z 0, ‖z'.base - z.base‖ ≤ r → ∀ s ≤ K, (∀ i, ρ z i z' ≤ (ℓ : ℝ) ^ (-s)) → z' ∈ shell a z s
  bdd {R : ℝ} : R < 1 → ∀ᶠ B in atTop, ∀ z ∈ Y, ∀ z', ‖z'.entry‖ ≤ R → ∀ i, ρ z i z' ≤ B

theorem mul_pow_le {x s : ℝ} {k : ℕ} : x * ℓ ^ k ≤ (ℓ : ℝ) ^ (-s) ↔ x ≤ (ℓ : ℝ) ^ (-(s + k)) := by
  rw [neg_add', Real.rpow_sub_natCast p_pos.ne', le_div_iff₀ (pow_pos p_pos _)]

theorem mul_pow_le_one {x : ℝ} {k : ℕ} : x * ℓ ^ k ≤ 1 ↔ x ≤ (ℓ : ℝ) ^ (-k : ℝ) := by simpa using mul_pow_le (s := 0)

theorem eventually_cuts (h : Local.Tame Y) (p : 0 < c) {j} (l : ∀ z ∈ Y, c ≤ margin j z) : ∀ᶠ a in atTop, Nonempty (Cuts Y a) := by
  obtain ⟨b, U, G, ω, ch, su, sub⟩ : ∃ b U G ω, IsChart b U G ω ∧ Suits U G (fun _ : Unit => 1) ∧ Y ⊆ U := by
    obtain ⟨⟨b, i⟩, d, q, o⟩ := And.intro h.exists_box h.off
    obtain ⟨U, ω, A, B, -⟩ := exists_charts (n := n) b fun _ : Unit => 1
    obtain ⟨k, m, B⟩ := B j _ (lt_min p q)
    obtain ⟨G, A, E⟩ := A j k m
    exact ⟨b, _, G, _, A, E, fun z m => B z (i m) (min_le_of_right_le (o z m)) fun _ => min_le_of_left_le (by simpa using l z m)⟩
  obtain ⟨d, q, k⟩ : ∃ c > 0, ∀ z ∈ Y, c ≤ ‖form (.of z.log) j‖ ∧ c ≤ (z.base.leg (form z.mat.adjugate j) : ℝ) := by
    obtain ⟨⟨A, _, a⟩, ⟨B, _, b⟩, D, _, d⟩ := And.intro (su.moving.abs_first j).bdd (And.intro (su.moving.abs_second j).bdd (su.moving.abs_third j).bdd)
    simp only [id] at a b d
    refine ⟨min (c / (B * D)) (c / (A * D)), by positivity, fun s m => ⟨min_le_of_left_le ?_, min_le_of_right_le ?_⟩⟩ <;>
      grw [div_le_iff₀ (by positivity), l s m, margin, ← d s (sub m)]
    exacts [by grw [← b s (sub m)], by grw [← a s (sub m), mul_left_comm]]
  obtain ⟨C, ⟨τ, e, J, _, φ, g, g', R, -, H⟩, C₀⟩ := ((su.cut () one_pos).and (eventually_ge_atTop 0)).exists
  simp only [Units.val_one, Shtuka.translate_one] at H
  choose κ κ₀ κ₁ using fun i => exists_norm_btwn ℂ_[ℓ] (p_rpow_pos (e i * C))
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_p (mul_lt_mul_of_pos_left (lt_add_one C) (g i).2))
  obtain ⟨δ, T, δ₀⟩ := ((tame_thick h).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_mem_shell h q k, shell_small h δ₀] with a ⟨sm, E⟩ near
  obtain ⟨⟨D, E⟩, D', t⟩ := And.intro E.exists (shell_touches h a).exists
  obtain ⟨s, o⟩ := exists_nat_ge (C + 1 + C + D)
  obtain ⟨r, A, r₀⟩ := ((E (C + 1 + C)).and self_mem_nhdsWithin).exists
  obtain ⟨M, Mr⟩ := ((tendsto_rpow_neg.comp tendsto_natCast_atTop_atTop).eventually_le_const r₀).exists
  let ρ (z i z') : ℝ := eqn (n := n) j z z' i * ℓ ^ s
  have ρ_le (z) (m : z ∈ Y) (u z') (i : z' ∈ shell a z (u + s + D')) (k) : ρ z k z' ≤ (ℓ : ℝ) ^ (-u) := mul_pow_le.2 (((t z m z' _).1 i).eqn_le ..)
  refine ⟨ρ, M, fun {S α Z v z y N} MN mv m F b => ?_, ?_, fun K => ?_, fun {Q} l => ?_⟩
  · refine ⟨mv.saturated, ?_, fun _ i _ => ?_, fun i => ?_, T.bdd.imp fun _ => .imp_right fun k s i w o => k w ⟨_, m i, near _ (m i) _ w o.1⟩,
      ⟨j, d, q, fun s i w o => sm _ (m i) _ w o.1⟩, Fin n × (J ⊕ Fin n), inferInstance,
      fun k s w => k.2.elim (φ · (z s, gap a (z s) w k.1)) fun i => τ i (z s, gap a (z s) w k.1) * ‖κ i‖, ?_, fun u i => ?_⟩
    · have := NeZero.pos n; simp; omega
    · cases i <;> simp only [sizes, ρ, eqn] <;> positivity
    · cases i; exacts [(isSize_base mv.saturated F).mul_pow N, (isSize_eqn mv _ _).mul_pow s]
    · rintro ⟨k, i | i⟩; exacts [isSize_gap ch mv (m.mono_right sub) (g' i) a k, (isSize_gap ch mv (m.mono_right sub) (g i).1 a k).mul_norm ((p_rpow_pos _).trans (κ₀ i))]
    refine (and_iff_right_of_imp ?_).2 fun w ⟨w₀, w₁⟩ ⟨k, x⟩ => ?_
    · refine fun N => Set.ext fun w => ⟨fun o => ⟨fun k => (N w o k).le, o.2⟩, fun o => ⟨fun k => ?_, o.2⟩⟩
      refine sub_self C ▸ ((H _ (sub (m i)) C le_rfl (gap a (z u) w k)).2 (fun x => o.1 (k, .inl x)) fun x => ?_).1
      grw [Real.rpow_neg p_pos.le, (le_div_iff₀ ((p_rpow_pos _).trans (κ₀ x))).2 (o.1 (k, .inr x)), one_div]
      exact inv_anti₀ (p_rpow_pos _) (κ₀ x).le
    have := (H _ (sub (m i)) (C + 1) (by simp) _).1 <| A _ (m i) _ w w₀ (by simpa using (sub_le ((mul_pow_le_one.1 (w₁ none)).trans (p_rpow_le.2 (by simpa))) (b u i)).trans Mr) _ le_rfl
      (fun x => (mul_pow_le_one.1 (w₁ (some x))).trans (by simpa only [p_rpow_le, neg_le_neg_iff])) k
    obtain x | x := x; · exact ((H _ (sub (m i)) (C + 1) (by simp) _).2 this.1 this.2).2.2 x
    exact (mul_le_mul_of_nonneg_right (this.2 x) (norm_nonneg _)).trans_lt (by rw [Real.rpow_neg p_pos.le, inv_mul_lt_one₀ (p_rpow_pos _)]; exact κ₁ x)
  · exact (eventually_ge_atTop (s + D')).mono fun B b z m u w i => ρ_le z m u w (antitone_shell _ _ (by linarith) i)
  · exact (E K).mono fun r E z m w i d u l k => E z m _ w i d u l fun x => (mul_pow_le.1 (k x)).trans (p_rpow_le.2 (by linarith))
  choose B _ N using fun i => ((isSize_eqn su.moving j i).mul_pow s Q l).bdd
  exact (eventually_all.2 fun i => eventually_ge_atTop (B i)).mono fun _ o z m w k i => (N i (z, w) ⟨sub m, k⟩).trans (o i)

end SteinbergForms.Filling.Cells
