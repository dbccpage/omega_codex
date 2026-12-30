import Gln.GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.Defs
import Gln.GaussianModel.AllRanks.Variety.SystemProducts

noncomputable section

namespace FormsAsCovers.Sheaf.Zero
open GaussianFoundations.Laurent QuaternionForms Grand.Variety Finset MulOpposite
open scoped Pointwise ENNReal

variable {F Ω ι α : Type} [OpField F] [OpField Ω] [MulAction 𝔖 α] {X X' Y : Submodule Ωᵐᵒᵖ (ι → Ω)} {A B C : Finset ι} {q : ι → Ω}

def killed (q : ι → Ω) (B : Finset ι) : Submodule Ωᵐᵒᵖ (ι → Ω) :=
  ⨅ v ∈ B, (DistribSMul.toLinearMap Ωᵐᵒᵖ Ω (q v)).ker.comap (.proj v)

@[simp] theorem mem_killed {x} : x ∈ killed q B ↔ ∀ v ∈ B, q v * x v = 0 := by simp [killed]

theorem killed_le (h : B ⊆ C) : killed 1 C ≤ killed q B := fun x m => mem_killed.2 fun v b => by
  rw [show x v = 0 by simpa using mem_killed.1 m v (h b), mul_zero]

theorem killed_insert [DecidableEq ι] (v) : killed q (insert v B) = killed q B ⊓ killed q {v} := by ext; simp [and_comm]

theorem Rk_killed : Rk X (killed 1 B) = Rk (X.map (.funLeft Ωᵐᵒᵖ Ω (Subtype.val : B → ι))) ⊥ := by
  rw [Rk.map_bot]; congr 1; ext; simp [funext_iff]

@[simp] theorem Rk_killed_ne : Rk X (killed 1 B) ≠ ∞ := by rw [Rk_killed]; simp

theorem ofReal_rankAt (p : ι → F →ₒ Ω) (V) : .ofReal (rankAt p B V) = Rk (values p V) (killed 1 B) := by
  rw [rankAt, ENNReal.ofReal_toReal (by simp), Rk_killed, values, values, Submodule.map_span, Set.image_image]; rfl

theorem rankAt_eq (p : ι → F →ₒ Ω) (V) : rankAt p B V = (Rk (values p V) (killed 1 B)).toReal := by
  rw [← ofReal_rankAt, ENNReal.toReal_ofReal (by simp [rankAt])]

def Over (z : α) (X : Submodule Ωᵐᵒᵖ (ι → Ω)) : Prop := ∀ g : 𝔖, g • z = z → ∀ x ∈ X, g • x ∈ X

theorem Over.killed {z : α} (h : Over z X) (B) : Over z (X ⊓ killed 1 B) := fun g e x m =>
  ⟨h g e x m.1, mem_killed.2 fun v b => by simp [show x v = 0 by simpa using mem_killed.1 m.2 v b]⟩

theorem Over.Rk_eq {z : α} (h : Over z X) {v} (a : q v ⫫ z) : Rk X (Zero.killed q {v}) = .ofReal ‖q v‖ * Rk X (Zero.killed 1 {v}) := by
  let I : RIdeal Ω := X.map (.proj v)
  obtain ⟨e, -, c⟩ := saturated_iff_img.1 (Rk.closed_closure I)
  obtain ⟨g, f, b⟩ := a.symm.exists_copy e
  have le : I ≤ img (g • e) := Submodule.map_le_iff_le_comap.2 fun x m => by
    obtain ⟨y, k⟩ := mem_img.1 (c ▸ Rk.le_closure I ⟨_, h g⁻¹ (inv_smul_eq_iff.2 f.symm) x m, rfl⟩)
    exact mem_img.2 ⟨g • y, by simpa using congrArg (g • ·) k⟩
  have null : Rk (img (g • e)) I = 0 := by
    have := Rk.add_of_le le bot_le
    rw [← Rk.closure_left I, c] at this
    exact (ENNReal.add_left_inj (a := .ofReal ‖e‖) (by simp)).1 (by simpa using this)
  have k (q : ι → Ω) : Rk X (Zero.killed q {v}) = .ofReal ‖q v * g • e‖ := by
    rw [Zero.killed, Finset.iInf_singleton, ← Rk.map_left,
      (Rk.mono_left le).antisymm ((Rk.triangle _ I _).trans (by rw [null, zero_add])), ← Rk.map_bot, ← rkOf_field, ← Rk_img]
    congr 1; ext; simp [mem_img, Dvd.dvd, mul_assoc, eq_comm]
  simp [k, b.symm.rank_mul]

theorem core [DecidableEq ι] {z : α} (h : Over z X) {g : ι → Ω} {ε : ℝ} (le : X ≤ X') (mul : ∀ x ∈ X, g * x ∈ X') (unit : ∀ u ∈ A, IsUnit (g u))
    (hq : ∀ v ∈ B, q v ⫫ z ∧ ‖q v‖ = ε ∧ q v * g v = 0) (a : A ⊆ C) (b : B ⊆ C) :
    .ofReal ε * Rk X (killed 1 B) + Rk X (killed 1 C) ≤ .ofReal ε * ∑ v ∈ B, Rk (X ⊓ killed 1 A) (killed 1 {v}) + Rk X' (killed 1 C) := by
  have low : .ofReal ε * Rk X (killed 1 B) ≤ Rk X (killed q B) := by
    clear b
    induction B using Finset.induction_on with
    | empty => simp [killed]
    | insert v B _ i =>
      obtain ⟨⟨a, rfl, -⟩, r⟩ := (Finset.forall_mem_insert ..).1 hq
      rw [killed_insert, killed_insert, Rk.inf_right, Rk.inf_right, mul_add, ← (h.killed B).Rk_eq a]
      exact add_le_add (i r) (Rk.mono_left (inf_le_inf_left _ (killed_le le_rfl)))
  have up : Rk (X ⊓ killed 1 A) (killed q B) ≤ .ofReal ε * ∑ v ∈ B, Rk (X ⊓ killed 1 A) (killed 1 {v}) := by
    rw [mul_sum, show killed q B = B.inf (killed q {·}) by ext; simp [Finset.inf_eq_iInf]]
    exact (Rk.finsetInf_le ..).trans (sum_le_sum fun v m => by rw [(h.killed A).Rk_eq (hq v m).1, (hq v m).2.1])
  have inj : Rk X (killed 1 A) ≤ Rk (X' ⊓ killed q B) (killed 1 A) := by
    refine le_trans ?_ (Rk.mono_left (X := X.map (.mulLeft Ωᵐᵒᵖ g)) (Submodule.map_le_iff_le_comap.2 fun x m =>
      ⟨mul x m, mem_killed.2 fun v b => by simp [← mul_assoc, (hq v b).2.2]⟩))
    rw [Rk.map_left]
    exact Rk.anti_right fun x m => mem_killed.2 fun u a => by simpa [(unit u a).mul_right_eq_zero] using mem_killed.1 m u a
  have split Y : Rk X' Y = Rk X Y + Rk X' (X ⊔ Y) := by rw [← Rk.sup_left, sup_eq_right.2 le]
  have key : Rk X (killed q B) ≤ Rk (X ⊓ killed 1 A) (killed q B) + Rk X' (X ⊔ killed 1 C) := by
    refine ENNReal.le_of_add_le_add_left (a := Rk X (killed 1 A)) (by simp) ?_
    rw [← add_assoc, ← Rk.inf_right, add_comm]
    refine (add_le_add (Rk.mono_left le) inj).trans ?_
    rw [← Rk.inf_right, split, inf_comm]
    exact add_le_add le_rfl (Rk.anti_right (sup_le_sup_left (le_inf (killed_le a) (killed_le b)) _))
  rw [split, add_comm (Rk X _), ← add_assoc]
  exact add_le_add (low.trans (key.trans (add_le_add up le_rfl))) le_rfl

theorem exists_completion (g : ι → Ω) {r : ℝ} (p : 0 ≤ r) (l : r ≤ 1) (h : ∀ u ∈ A, r ≤ ‖g u‖) : ∃ c, ‖c‖ ≤ 1 - r ∧ ∀ u ∈ A, IsUnit (g u + c) := by
  have s : (OpHom.id Ω).toNHom.Serves := fun g T x c f => OpField.swaps g T x c f
  choose w reg using fun u => OpField.regular (g u)
  obtain ⟨e, -, n⟩ := exists_idempotent Ω (r := 1 - r) (by linarith) (by linarith)
  obtain ⟨γ, a⟩ := s.exists_generic ((A.countable_toSet.image fun u => 1 - g u * w u).insert e)
  obtain ⟨δ, b⟩ := s.exists_generic ((A.countable_toSet.image g).insert (γ * e))
  refine ⟨γ * e * δ, (rank_mul_le_mid ..).trans_eq n, fun u m => ?_⟩
  have q : ‖1 - g u * w u‖ = 1 - ‖g u‖ := by rw [rank_one_sub (by rw [← mul_assoc, reg]), rank_mul_quasi (reg u)]
  replace a : ‖(1 - g u * w u) * γ * e‖ = _ := (a.mono (B := {1 - g u * w u, e}) (Set.pair_subset (.inr ⟨u, m, rfl⟩) (.inl rfl))).rank_mul
  rw [min_eq_left (by linarith [h u m]), mul_assoc] at a
  replace b : g u + γ * e * δ ∣ g u ∧ g u + γ * e * δ ∣ γ * e := (b.mono (B := {g u, γ * e}) (Set.pair_subset (.inr ⟨u, m, rfl⟩) (.inl rfl))).row
  generalize g u + γ * e * δ = z at b ⊢
  obtain ⟨y, k⟩ := OpField.regular z
  have zero {x} : z ∣ x → (1 - z * y) * x = 0 := by rintro ⟨x, rfl⟩; simp [sub_mul, ← mul_assoc, k]
  have f := rank_frobenius (1 - z * y) (1 - g u * w u) (γ * e)
  rw [a, mul_sub (1 - z * y), ← mul_assoc _ (g u), zero b.1, zero_mul, sub_zero, mul_one, zero b.2] at f
  exact .of_mul_eq_one y (sub_eq_zero.1 (by simpa using f)).symm

theorem exists_annihilator (g : Ω) {ε : ℝ} (p : 0 ≤ ε) (l : ‖g‖ ≤ 1 - ε) : ∃ q, ‖q‖ = ε ∧ q * g = 0 := by
  obtain ⟨w, h⟩ := OpField.regular g
  have i : g * w * (g * w) = g * w := by rw [← mul_assoc, h]
  obtain ⟨e, -, -, a, n⟩ := exists_part (IsIdempotentElem.one_sub i) p (by rw [rank_one_sub i, rank_mul_quasi h]; linarith)
  exact ⟨e, n, by rw [← a, mul_assoc]; simp [sub_mul, h]⟩

variable {p : ι → F →ₒ Ω} {T Φ : Set F}

theorem mem_values {t} (m : t ∈ T) : (p · t) ∈ values p T := Submodule.subset_span ⟨t, m, rfl⟩

theorem values_mono (h : T ⊆ Φ) : values p T ≤ values p Φ := Submodule.span_mono (Set.image_mono h)

theorem over_values : Over (Subtype.val : T → F) (values p T) := fun g e x m => by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨t, m, rfl⟩ := m; convert mem_values (p := p) m using 1; exact funext fun v => (map_smul (p v) g t).symm.trans (congrArg _ (congrFun e ⟨t, m⟩))
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | smul c x _ a => convert Submodule.smul_mem _ (op (g • c.unop)) a using 1; exact funext fun v => smul_mul' ..

theorem mul_mem_values {g x} (h : g ∈ values p T) (a : g ⫫ (Subtype.val : Φ → F)) (m : x ∈ values p Φ) : g * x ∈ values p (Φ * T) := by
  refine Submodule.span_le (p := (values p (Φ * T)).comap (.mulLeft Ωᵐᵒᵖ g)).2 ?_ m
  rintro _ ⟨f, m, rfl⟩
  change g * _ ∈ values p _
  rw [show g * (p · f) = (p · f) * g from funext fun v => ((p v).apart ((a.apply v).symm.apply ⟨f, m⟩)).commute.eq.symm]
  refine Submodule.span_le (p := (values p (Φ * T)).comap (.mulLeft Ωᵐᵒᵖ (p · f))).2 ?_ h
  rintro _ ⟨t, k, rfl⟩
  simpa [Pi.mul_def] using mem_values (p := p) (Set.mul_mem_mul m k)

theorem step [Countable ι] [DecidableEq ι] (f : Φ.Finite) (t : T.Finite) (one : 1 ∈ T) (ap : ∀ a ∈ Φ, ∀ b ∈ T, a ⫫ b) {g} (m : g ∈ values p T)
    {r ε : ℝ} (pos : 0 ≤ ε) (z : 0 ≤ r) (l : r + ε ≤ 1) (hA : ∀ u ∈ A, r + ε ≤ ‖g u‖) (hB : ∀ v ∈ B, ‖g v‖ ≤ r) (a : A ⊆ C) (b : B ⊆ C) :
    ε * rankAt p B Φ + rankAt p C Φ ≤ ε * ∑ v ∈ B, (rankAt p (insert v A) Φ - rankAt p A Φ) + rankAt p C (Φ * T) := by
  obtain ⟨c, n, unit⟩ := exists_completion g (by positivity) l hA
  choose! q hq zero using fun v m => exists_annihilator (g v + c) pos ((norm_add_le ..).trans (by linarith [hB v m]))
  have := f.to_subtype; have := t.to_subtype
  obtain ⟨σ, fix, off⟩ := Apart.exists_copy (x := (Subtype.val : T → F)) (z := (Subtype.val : Φ → F))
    (pi_apart.2 fun b => .symm (pi_apart.2 fun a => ap _ a.2 _ b.2)) ((g · + c), q)
  obtain ⟨og, oq⟩ := prod_apart.1 off
  have mem : (g · + c) ∈ values p T := by simpa [Pi.add_def] using add_mem m (Submodule.smul_mem _ (op c) (mem_values (p := p) one))
  have := core (q := σ • q) (ε := ε) (over_values (p := p) (T := Φ)) (values_mono (Set.subset_mul_left Φ one))
    (fun _ => mul_mem_values (over_values σ fix _ mem) og) (fun u m => (unit u m).map (MulSemiringAction.toRingHom 𝔖 Ω σ))
    (fun v m => ⟨oq.apply v, by simpa using hq v m, (smul_mul' ..).symm.trans (by rw [zero v m, smul_zero])⟩) a b
  have e v : Rk (values p Φ ⊓ killed 1 A) (killed 1 {v}) + Rk (values p Φ) (killed 1 A) = Rk (values p Φ) (killed 1 (insert v A)) := by
    rw [killed_insert, Rk.inf_right, add_comm]
  have fin : ∑ v ∈ B, Rk (values p Φ ⊓ killed 1 A) (killed 1 {v}) ≠ ∞ := by simp
  replace := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) this
  simpa [rankAt_eq, ← e, ENNReal.toReal_add, ENNReal.mul_eq_top, pos, ENNReal.toReal_sum] using this

end FormsAsCovers.Sheaf.Zero
