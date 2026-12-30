import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Opposite
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.GaussianFlags
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.DigitTransfer
import Gln.GaussianModel.Foundations.Motives.Readings.ExistenceClasses
import Gln.GaussianModel.Foundations.Motives.Readings.Basic

noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology MeasureTheory ProbabilityTheory GaussianFoundations.Flag
variable {L L' : Lin} [World L] [World L'] {I H : Type} [Group H] {ℓ : ℕ} [NeZero ℓ]

structure Loose (L : Lin) [World L] (ℓ : ℕ) (I : Type) extends Gauss L I where
  gate : Gate I (Fin ℓ) →* Aut L
  gate_q {γ c c'} : Relates γ c c' → gate γ • q c = q c'

theorem exists_positive (swaps : (Neutral : Class L).HasSwaps) (Λ : Limit.Power L L') (R : Readings.Rough L ℓ) :
    ∃ (G : Gauss L' ℕ) (τ : Gate ℕ (Fin ℓ) →* Aut L'), ∀ γ (T T' : Finset ℕ), Takes γ T T' → τ γ • G.q (ones T) = G.q (ones T') := by
  have le := Nat.hyperfilter_le_atTop
  obtain ⟨τ, g⟩ := exists_hom Λ.toEquivariantLimit R.gate (fun γ δ => le (R.gate_mul γ δ)) fun _ => exists_on_family _
  choose y U t law ny oy using fun i => exists_tends_of_law Λ.toEquivariantLimit (y := (R.up · {i})) (memLp_id_gaussianReal 2)
    (fun C c b => (R.gaussian i C c b).mono_left le) (Set.countable_range _) (R.on · i) (R.neutral · _)
  obtain ⟨u, inj, new⟩ := Site.exists_new (ℕ × ℕ) (Set.countable_range R.site)
  obtain ⟨d, e⟩ := (R.site.injective.sumElim inj fun a b e => new b ⟨a, e⟩).surjective_comp_right (Sum.elim Prod.fst Prod.fst)
  have own i : (Set.range fun j => R.site (i, j)) ⊆ d ⁻¹' {i} := Set.range_subset_iff.2 fun j => congrFun e (.inl (i, j))
  have ex i : ∃ z, y i + z = 0 ∧ z.In (Neutral ·) ∧ z.In (On (d ⁻¹' {i}) ·) := by
    obtain ⟨z, o, n, S, s, k⟩ := exists_opposite swaps Λ (t i) (U i) (R.neutral · _)
    obtain ⟨g, fix, l⟩ := Limit.exists_into (F := d ⁻¹' {i}) (Set.countable_range fun j => R.site (i, j)) s
      (Set.infinite_of_injective_forall_mem (inj.comp (Prod.mk_right_injective i)) fun j => ⟨congrFun e (.inr (i, j)), fun ⟨_, h⟩ => new _ ⟨_, h⟩⟩)
    exact ⟨z.map (.ofEmb (perm g)), by rw [← (oy i).perm_eq fix, ← (Map.isEmb_ofEmb _).map_add, o, Flag.map_zero], fun t => (neutral_perm g).2 (n t),
      fun t => On.mono (On.image (k t) g) (l.trans (Set.union_subset (Set.inter_subset_right.trans (own i)) le_rfl))⟩
  choose z o nz oz using ex
  obtain ⟨G, h⟩ := exists_gauss d o law ny nz (fun i t => On.mono (oy i t) (own i)) oz
  have ex T : ∃ w : ℕ → L.SubspaceFlag, UnifSq (hyperfilter ℕ) w ∧ (∀ n, (w n).In (Neutral ·)) ∧ (toLim Λ.toEquivariantLimit).Tends w (G.q (ones T)) ∧
      Tendsto (fun n => d2 (w n) (R.up n T)) atTop (𝓝 0) := by
    induction T using Finset.induction with
    | empty =>
      refine ⟨_, unifSq_const 0, fun _ => (isLat_class _).zero, by simpa [G.additive.zero] using tends_const Λ 0,
        (R.add (T := ∅) (T' := ∅) (by simp)).congr fun n => ?_⟩
      have := d2_smul_smul (R.up n ∅) zero_le_two zero_le_one
      norm_num at this; simp [Flag.add_self, this, d2_comm 0]
    | insert i T m ih =>
      obtain ⟨w, V, k, a, b⟩ := ih
      have dis := Finset.disjoint_singleton_left.2 m
      have k n := (R.neutral n {i}).add (k n) (isLat_class _) (closed_neutral _)
      choose S s o using fun n => exists_sites (R.up n {i} + w n)
      obtain ⟨v, c, -⟩ := exists_tends Λ.toEquivariantLimit ((U i).add V) (Set.countable_iUnion s) (fun n t => On.mono (o n t) (Set.subset_iUnion S n)) k
      rw [Finset.insert_eq]
      refine ⟨_, (U i).add V, k, ?_, squeeze_zero (fun _ => d2_nonneg ..) (fun n => ?_) (by simpa only [add_zero] using b.add (R.add dis))⟩
      · rwa [ones_union dis, G.additive, show ones {i} = .single i 1 by ext; simp [ones_apply, Finsupp.single_apply, eq_comm], h,
          ← (t i).add a (U i) V c (by simp)]
      · grw [d2_triangle _ (R.up n {i} + R.up n T), d2_add_add_le]; simp
  choose w V _ a b using ex
  refine ⟨G, τ, fun γ T T' k => smul_eq_of_tends (g γ) (a T) (a T') (V T) (V T') (.mono_left ?_ le)⟩
  refine squeeze_zero (fun _ => d2_nonneg ..) (fun n => ?_) (by simpa only [add_zero] using ((b T).add (R.same k)).add (b T'))
  grw [d2_triangle _ (R.up n T'), d2_triangle _ (R.gate n γ • R.up n T), Aut.d2_smul, d2_comm (w T' n)]

namespace Gauss
variable (G : Gauss L I) {c₀ : I →₀ ℝ} (τ : H →* Aut L)

theorem smul_eq_of_mem {P : H → (I →₀ ℝ) → (I →₀ ℝ) → Prop} (inv : ∀ γ c c', P γ c c' → P γ⁻¹ c' c)
    (h : ∀ γ c c', P γ c c' → ∀ t, ∀ x ∈ G.q c t, (τ γ).1.1 x ∈ G.q c' t) {γ c c'} (p : P γ c c') : τ γ • G.q c = G.q c' :=
  Flag.ext fun t => Split.smul_eq (smul_le.2 (h _ _ _ p t)) (map_inv τ γ ▸ smul_le.2 (h _ _ _ (inv _ _ _ p) t))

theorem exists_blocks (h : ∀ γ, τ γ • G.q (-c₀) = G.q (-c₀)) (s : Finset ℝ) : ∃ g : H →* End L, (∀ γ, Neutral.HasMap (g γ)) ∧
    (∀ γ c c', τ γ • G.q c = G.q c' → ∀ t, ∀ x ∈ G.q c t, g γ x ∈ G.q c' t) ∧ ∀ t ∈ s, ∀ γ, ∀ x ∈ G.q c₀ t, g γ x ∈ G.q c₀ t := by
  induction s using Finset.induction with
  | empty => exact ⟨ofAut.comp τ, fun γ => (τ γ).2.1, fun γ c c' e t => smul_le.1 congr($e t).le, by simp⟩
  | insert t s _ ih =>
    obtain ⟨g, n, a, b⟩ := ih
    let e := G.proj c₀ t
    have k γ u : e (g γ (e u)) = e (g γ u) := (sub_eq_zero.1 (by
      rw [← map_sub, ← map_sub]; exact (G.proj_eq ..).2 ⟨zero_mem _, by rw [sub_zero]; exact G.mem_above _ (a γ _ _ (h γ)) (G.sub_mem ..)⟩)).symm
    have k₁ u : e (e u) = e u := by simpa using k 1 u
    have k₂ γ δ u : e (g γ (g δ (e u))) = e (g γ (g δ u)) := by simpa using k (γ * δ) u
    have keeps {γ c c' t} (h : ∀ x ∈ G.q c t, g γ x ∈ G.q c' t) x (m : x ∈ G.q c t) : (e * g γ + g γ * (1 - e)) x ∈ G.q c' t :=
      add_mem (G.proj_keeps _ _ _ _ (h x m)) (h _ (_root_.sub_mem m (G.proj_keeps _ _ _ _ m)))
    refine ⟨⟨⟨fun γ => e * g γ + g γ * (1 - e), by simp⟩, fun γ δ => Lin.Map.ext fun u => by simp [k, k₁, k₂]⟩,
      fun γ => ((G.neutral_proj ..).comp (n γ)).add ((n γ).comp (.sub .one (G.neutral_proj ..))), fun γ c c' p t => keeps (a γ c c' p t),
      (Finset.forall_mem_insert ..).2 ⟨fun γ x m => by simp [e, G.proj_fix _ _ m, G.proj_mem], fun t m γ => keeps (b t m γ)⟩⟩

theorem exists_graded (h : ∀ γ, τ γ • G.q (-c₀) = G.q (-c₀)) {ε : ℝ} (p : 0 < ε) : ∃ σ : H →* Aut L,
    (∀ γ c c', τ γ • G.q c = G.q c' → σ γ • G.q c = G.q c') ∧ ∀ γ, d2 (σ γ • G.q c₀) (G.q c₀) ≤ ε := by
  obtain ⟨z, f, d, -, -, k⟩ := exists_isFinite (G.q c₀) (half_pos p)
  let P (X : L.Sub Unit) (s : Finset ℝ) := ∀ σ : Aut L, (∀ t ∈ s, σ • G.q c₀ t = G.q c₀ t) → σ • X = X
  have := k (fun X => ∀ᶠ s in atTop, P X s) ⟨by simp [P], by simp [P],
    fun a b => (a.and b).mono fun _ h σ k => by simp [h.1 σ k, h.2 σ k], fun a b => (a.and b).mono fun _ h σ k => by simp [h.1 σ k, h.2 σ k]⟩
    fun t => (eventually_ge_atTop {t}).mono fun s l σ h => h t (by simpa using l)
  obtain ⟨s, fix⟩ := ((eventually_all_finite f (p := P)).2 (Set.forall_mem_range.2 this)).exists
  obtain ⟨g, n, a, b⟩ := G.exists_blocks τ h s
  refine ⟨toAut g n, fun γ c c' => G.smul_eq_of_mem (toAut g n) (P := fun γ c c' => τ γ • G.q c = G.q c') (fun γ c c' e => by simp [← e]) a, fun γ => ?_⟩
  have e : toAut g n γ • z = z := Flag.ext fun t => fix _ ⟨t, rfl⟩ _ fun t m => Split.smul_eq (smul_le.2 (b t m γ)) (smul_le.2 (b t m γ⁻¹))
  grw [d2_triangle _ (toAut g n γ • z), Aut.d2_smul, e, d2_comm]; linarith

end Gauss

theorem layers (R : Finset I) (c c' : I → ℝ) {P : (I →₀ ℝ) → (I →₀ ℝ) → Prop} (zero : P 0 0)
    (step : ∀ d d' τ, ∀ a ≥ (0 : ℝ), P d d' → P (d + a • ones {i ∈ R | τ ≤ c i}) (d' + a • ones {i ∈ R | τ ≤ c' i})) (τ : ℝ) :
    P (.indicator R fun i _ => max (c i - τ) 0) (.indicator R fun i _ => max (c' i - τ) 0) := by
  classical
  obtain ⟨V, h⟩ : ∃ V : Finset ℝ, ∀ i ∈ R, (c i ≤ τ ∨ c i ∈ V) ∧ (c' i ≤ τ ∨ c' i ∈ V) := ⟨R.image c ∪ R.image c', by grind⟩
  induction V using Finset.induction_on_min generalizing τ with
  | empty => convert zero <;> ext i <;> simp <;> grind
  | insert σ V lt ih =>
    obtain l | l := le_or_gt σ τ; exact ih τ (by grind)
    convert step _ _ σ (σ - τ) (by linarith) (ih σ (by grind)) using 1 <;> ext i <;> simp [ones_apply] <;> grind

def gatesOn (A : Type) (T : Set I) : Subgroup (Gate I A) := ⟨⟨⟨{γ | GateOn T γ.1}, GateOn.mul⟩, GateOn.one⟩, GateOn.inv⟩

theorem Gauss.exists_loose (G : Gauss L ℕ) (Λ : Limit.Power L L') (τ : Gate ℕ (Fin ℓ) →* Aut L)
    (h : ∀ γ (T T' : Finset ℕ), Takes γ T T' → τ γ • G.q (ones T) = G.q (ones T')) : Nonempty (Loose L' ℓ ℕ) := by
  classical
  have le := Nat.hyperfilter_le_atTop
  choose σ keep near using fun n => G.exists_graded (c₀ := -ones (.range n)) (τ.comp (gatesOn _ (Finset.range n : Set ℕ)).subtype)
    (fun γ => by rw [neg_neg]; exact h _ _ _ fun x y => (GateOn.eqOn γ.2).symm) (Nat.one_div_pos_of_nat (n := n))
  let ρ (n : ℕ) (γ : Gate ℕ (Fin ℓ)) := if m : GateOn (Finset.range n : Set ℕ) γ.1 then σ n ⟨γ, m⟩ else 1
  have eq {n : ℕ} {γ : Gate ℕ (Fin ℓ)} (m : GateOn (Finset.range n : Set ℕ) γ.1) : ρ n γ = σ n ⟨γ, m⟩ := dite_eq_left m
  have big (T : Finset ℕ) := tendsto_finset_range.eventually_ge_atTop T
  have ev (γ : Gate ℕ (Fin ℓ)) : ∀ᶠ n in atTop, GateOn (Finset.range n) γ.1 := let ⟨T, g⟩ := Gate.exists_finset γ; (big T).mono fun _ l => g.mono l
  obtain ⟨g, t⟩ := exists_hom Λ.toEquivariantLimit ρ (fun γ δ => le (((ev γ).and (ev δ)).mono fun n ⟨a, b⟩ => by
    rw [eq a, eq b, eq (γ := γ * δ) (a.mul b), ← map_mul]; rfl)) fun _ => exists_on_family _
  refine ⟨G.map Λ.emb, g, fun {γ c c'} r => smul_eq_of_tends (t γ) (tends_const Λ _) (tends_const Λ _) (unifSq_const _) (unifSq_const _) (.mono_left ?_ le)⟩
  have low (c : ℕ →₀ ℝ) : ∀ᶠ m in atTop, ∀ i, -c i ≤ m := by simpa using (eventually_all_finite c.finite_range).2 fun x _ => eventually_ge_atTop (-x)
  obtain ⟨m, p, a, a'⟩ := ((eventually_ge_atTop 0).and ((low c).and (low c'))).exists
  refine squeeze_zero' (.of_forall fun _ => d2_nonneg ..) ?_ (by simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul m)
  filter_upwards [ev γ, big c.support, big c'.support] with n k s s'
  have e := layers (.range n) c c' (P := fun d d' => τ γ • G.q d = G.q d') (by simp [G.additive.zero]) (fun d d' t a p e => by
    rw [G.additive, G.additive, G.smul _ p, G.smul _ p, Aut.smul_add, e, smul_comm, h]
    convert (r t).inter k using 1 <;> ext <;> simp [and_comm]) (-m)
  have cut {c : ℕ →₀ ℝ} (s : c.support ≤ .range n) (a : ∀ i, -c i ≤ m) :
      G.q c = G.q (.indicator (.range n) fun i _ => max (c i - -m) 0) + m • G.q (-ones (.range n)) := by
    rw [← G.smul _ p, ← G.additive]; congr 1; ext i; have := @s i; have := a i; simp [ones_apply] at *; grind
  rw [eq k, cut s a, cut s' a', Aut.smul_add, keep n ⟨γ, k⟩ _ _ e, smul_comm]
  grw [d2_add_add_le, d2_smul _ _ p, near]; simp

theorem exists_loose (swaps : (Neutral : Class L).HasSwaps) :
    ∃ (L' : Lin) (_ : World L') (_ : Ext L L'), ∀ (ℓ) [NeZero ℓ], Readings.Rough L ℓ → Nonempty (Loose L' ℓ ℕ) := by
  obtain ⟨K, _, ⟨Λ⟩⟩ := Limit.exists_power L
  obtain ⟨M, w, ⟨Γ⟩⟩ := Limit.exists_power K
  exact ⟨M, w, Γ.emb.comp Λ.emb, fun ℓ _ R => let ⟨G, τ, h⟩ := exists_positive swaps Λ R; G.exists_loose Γ τ h⟩

end GaussianFoundations.Motives.Split
