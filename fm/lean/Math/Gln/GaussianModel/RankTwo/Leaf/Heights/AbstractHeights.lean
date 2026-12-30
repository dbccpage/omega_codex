import Gln.GaussianModel.RankTwo.Leaf.Heights.DirectImageRank
import Gln.GaussianModel.RankTwo.Leaf.Heights.GeneralConstants

noncomputable section
namespace RankTwoForms.Leaf.Base
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset Functions
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {A B : Pt → F.Sub ι} {N T : Pt → F.Sub Unit}
  {Γ : F.Sub ι} {S R : Set Site} {b c η : ℝ}

variable (𝓕) in
structure Gauge where
  ht {ι : Type} [Finite ι] : (Pt → F.Sub ι) → ℝ
  nonneg {ι : Type} [Finite ι] {A : Pt → F.Sub ι} : 𝓕.Fn A → 0 ≤ ht A
  const {ι : Type} [Finite ι] (X : F.Sub ι) : ht (fun _ => X) ≤ 0
  le_size {b : ℝ} {A : Pt → F.Sub Unit} : 𝓕.Size b A → ht A ≤ b
  submodular {ι : Type} [Finite ι] {A B : Pt → F.Sub ι} : 𝓕.Fn A → 𝓕.Fn B → ht (fun z => A z ⊔ B z) + ht (fun z => A z ⊓ B z) ≤ ht A + ht B
  map {ι κ : Type} [Finite ι] [Finite κ] {A : Pt → F.Sub ι} (f : Mat ι κ) : 𝓕.Fn A → ht (fun z => (A z).map f) ≤ ht A
  perm {ι : Type} [Finite ι] {A : Pt → F.Sub ι} (g) : 𝓕.Fn A → ht (fun z => GaussianFoundations.perm g (A z)) = ht A
  sup_pow {ι : Type} [Finite ι] {A : Pt → F.Sub ι} {Q : F.Sub Unit} {S : Set Site} : 𝓕.Fn A → (∀ z, On S (A z)) → On Sᶜ Q → ht (A · ⊔ Q.pow ι) = (1 - rk Q) * ht A

variable (𝓕) in
structure Height extends Gauge 𝓕 where
  closed {ι : Type} [Finite ι] {A : Pt → F.Sub ι} {c : ℝ} : 𝓕.Fn A → (∀ η > 0, ∃ B, 𝓕.Fn B ∧ (∀ᶠ z in generic, dist (B z) (A z) ≤ η) ∧ ht B ≤ c + η) → ht A ≤ c
  twist {v : ℕ} {A : Pt → F.Sub (Fin v)} {a c : Qbar} {ε w w' : ℝ} : 𝓕.Fn A → a ≠ 0 → (∀ z, 𝒜.zeros v (a * z.2 + c) ε ≤ A z) → 0 ≤ ε → w ∈ Set.Icc ε v →
    w' ∈ Set.Icc ε v → ht (A · ⊓ 𝒜.polys v w) ≤ ht (A · ⊓ 𝒜.polys v w') + (w - w' + ε) * (v - rank A)

namespace Gauge
variable (H : Gauge 𝓕) (a : 𝓕.Fn A)
include a

theorem inf (b : 𝓕.Fn B) : H.ht (fun z => A z ⊓ B z) ≤ H.ht A + H.ht B := by linarith [H.submodular a b, H.nonneg (a.sup b)]
theorem sup (b : 𝓕.Fn B) : H.ht (fun z => A z ⊔ B z) ≤ H.ht A + H.ht B := by linarith [H.submodular a b, H.nonneg (a.inf b)]
theorem inf_const (X) : H.ht (A · ⊓ X) ≤ H.ht A := by linarith [H.inf a (.const X), H.const X]
theorem sup_const (X) : H.ht (A · ⊔ X) ≤ H.ht A := by linarith [H.sup a (.const X), H.const X]

theorem comap (f : Mat κ ι) : H.ht (fun z => (A z).comap f) ≤ H.ht A := by
  have e z : (A z).comap f = (((A z).map .inr ⊔ ker .snd) ⊓ relOfMat f).map .fst := by
    rw [← Lin.Sub.comap_map, ← relPreimage, relPreimage_relOfMat]; ext; simp
  simp only [e]
  grw [H.map, H.inf_const, H.sup_const, H.map] <;> fun_prop

omit a in
abbrev graded : Graded F where
  Size b A := 𝓕.Fn A ∧ H.ht A ≤ b
  const X := ⟨.const X, H.const X⟩
  inf a b := ⟨a.1.inf b.1, (H.inf a.1 b.1).trans (add_le_add a.2 b.2)⟩
  map f a := ⟨a.1.map f, (H.map f a.1).trans a.2⟩
  comap f a := ⟨a.1.comap f, (H.comap a.1 f).trans a.2⟩

variable [Complete F] [IsRich F] (cS : S.Countable) (o : ∀ z, On S (A z))
include cS o

theorem inf_pow {Q : F.Sub Unit} (q : On Sᶜ Q) : H.ht (A · ⊓ Q.pow ι) = rk Q * H.ht A := by
  refine le_antisymm (by linarith [H.submodular a (.const (Q.pow ι)), H.const (Q.pow ι), H.sup_pow a o q]) ?_
  obtain ⟨C, -, oC, i⟩ := rich_top.exists_isCompl_off auxiliaryOperator_top cS q
  have e z : A z ⊓ Q.pow ι ⊔ C.pow ι = A z ⊔ C.pow ι := by
    conv_rhs => rw [← inf_top_eq (A z), ← pow_top, ← i.sup_eq_top, inf_pow_sup (On.indep_compl (o z) q) (On.indep_compl (o z) oC)]
    rw [sup_assoc, sup_eq_right.2 (inf_le_right (b := C.pow ι))]
  have := H.sup_const (a.inf (.const (Q.pow ι))) (C.pow ι)
  simpa [e, H.sup_pow a o oC, eq_sub_of_add_eq (rk_add_of_isCompl i)] using this

theorem pack {Φ : F.Sub (ι ⊕ Unit)} (φ : IsPacking Φ) (q : On Sᶜ Φ) : H.ht (fun z => GaussianFoundations.pack Φ (A z)) = H.ht A / Nat.card ι := by
  rw [div_eq_inv_mul, ← φ.rk_base, ← H.inf_pow a cS o (Class.packBase _ q)]
  apply le_antisymm
  · simpa only [φ.packs.pack_inf_base] using (H.graded.pack Φ ⟨a.inf (.const ((packBase Φ).pow ι)), le_rfl⟩).2
  · simpa only [φ.packs.unpack_pack] using (H.graded.unpack Φ ⟨(Fn.const Φ).pack a, le_rfl⟩).2

omit a cS o

theorem le_card_mul (h : 𝓕.Size b A) : H.ht A ≤ Nat.card ι * b := by
  cases isEmpty_or_nonempty ι
  · simpa [show A = fun _ => ⊥ from funext fun z => rk_eq_zero.1 (le_antisymm (by simpa using rk_le_card (A z)) (by simp))] using H.const _
  obtain ⟨S, c, o⟩ := h.fn.exists_on
  obtain ⟨Φ, φ, -, q⟩ := (rich_top (Ω := F)).ample.exists_packing ι c
  rw [← div_le_iff₀' (Nat.cast_pos.2 Nat.card_pos), ← H.pack h.fn c o φ q]
  exact H.le_size (𝓕.graded.pack Φ h)

theorem const_inf_pow [Nonempty ι] (n : 𝓕.Fn N) (c : S.Countable) (o : ∀ z, On S (N z)) (g : On Sᶜ Γ) : H.ht (fun z => Γ ⊓ (N z).pow ι) = rk Γ * H.ht N := by
  have a := (Fn.const Γ).inf n.pow
  obtain ⟨R, r, oR⟩ := exists_on Γ
  obtain ⟨Φ, φ, -, q⟩ := (rich_top (Ω := F)).ample.exists_packing ι (c.union r)
  have q' : On Sᶜ Φ := by sites
  have := H.pack a (c.union r) (fun z => by sites [o z]) φ q
  have e := H.inf_pow n c o (Class.pack _ q' g)
  simp only [φ.packs.pack_inf_pow (On.indep_compl (o _) q').symm, pow_unit, inf_comm (GaussianFoundations.pack ..)] at this e
  rwa [this, φ.rk_pack (by sites), div_mul_eq_mul_div, div_left_inj' (Nat.cast_pos.2 Nat.card_pos).ne'] at e

end Gauge

variable [Complete F] [IsRich F]

theorem exists_down [Nonempty ι] (a : 𝓕.Fn A) (cS : S.Countable) (cR : R.Countable) (d : Disjoint R S) (o : ∀ z, On S (A z)) (g : On S Γ) (p : 0 < c)
    (e : rank (Γ ⊔ A ·) - rank A = c) (q : 0 < η) : ∃ D : F.Sub ι → F.Sub Unit, ∀ B, 𝓕.Fn B → (∀ z, On (S ∪ R) (B z)) →
      𝓕.Fn (fun z => D (B z)) ∧ (∀ H : Gauge 𝓕, H.ht (fun z => D (B z)) ≤ H.ht (B · ⊓ Γ) / c) ∧
      ∀ᶠ z in generic, ∀ N, On R N → dist (D (B z)) N ≤ dist (B z) (A z ⊔ N.pow ι) / c + η := by
  obtain ⟨C, l, oC, r, near⟩ := a.exists_general (mul_pos q p) cR (fun z => On.compl (o z) d) (On.compl g d)
  obtain ⟨U, dU, cU, oC⟩ := On.exists_countable oC
  obtain ⟨Φ, φ, -, oΦ⟩ := (rich_top (Ω := F)).ample.exists_packing ι ((cS.union cR).union cU)
  obtain ⟨V, dV, cV, oV⟩ := On.exists_countable oΦ
  have n : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  replace r : rk (pack Φ C) = c / Nat.card ι := by rw [φ.rk_pack (by sites), r, e]
  obtain ⟨k, new⟩ := exists_cancel (E' := ⊥) (E := pack Φ C) (bot_lt_iff_ne_bot.2 (rk_eq_zero.not.1 (by rw [r]; positivity))) (cU.union cV) (Class.bot _)
    (Class.pack _ (On.inr oV) (On.inl oC)) (cS.union cR)
  refine ⟨fun X => k.down (pack Φ (X ⊓ C)), fun B b oB => ?_⟩
  have on {X} (x : On (S ∪ R) X) : On (S ∪ R ∪ U) (X ⊓ C) := Class.inf _ (On.inl x) (On.inr oC)
  have on' {X} (x : On (S ∪ R) X) : On (S ∪ R ∪ U ∪ V) (pack Φ (X ⊓ C)) := Class.pack _ (On.inr oV) (On.inl (on x))
  have dis : Disjoint k.new (S ∪ R ∪ U ∪ V) := by rw [Set.union_assoc]; exact new.union_right k.disjoint.symm
  refine ⟨by unfold Cancel.down; fun_prop, fun H => ?_, near.mono fun z h N oN => ?_⟩
  · have eq (X : F.Sub Unit) : k.down X = (k.along Unit).preimage ((X ⊓ k.Q.pow _).left _) := by
      rw [left_inf, Lin.Map.preimage_inf, pow_left, top_unique (Lin.Map.image_le_iff.1 (le_sup_left.trans (k.range_along.trans_le (pow_mono (Q' := k.Q) (by simp)))))]
      simp [Cancel.down]
    simp only [eq]
    refine (H.graded.preimage _ (H.graded.left ⟨by fun_prop, le_rfl⟩)).2.trans ?_
    rw [H.inf_pow (by fun_prop) (((cS.union cR).union cU).union cV) (fun z => on' (oB z)) (On.compl k.on_Q dis.symm),
      H.pack (by fun_prop) ((cS.union cR).union cU) (fun z => on (oB z)) φ oΦ, Nat.card_fin, ← mul_assoc, eq_inv_of_mul_eq_one_left k.scale, r, rk_bot, sub_zero,
      inv_mul_eq_div, div_div_div_cancel_right₀ n.ne']
    gcongr
    simpa only [inf_assoc, inf_eq_right.2 l] using H.inf_const (b.inf (.const Γ)) C
  have oN' : On (S ∪ R) (N.pow ι) := Class.pow _ (On.inr oN)
  have eq : k.down (pack Φ (N.pow ι ⊓ C)) = N := by
    rw [φ.packs.pack_inf, φ.packs.pack_pow (by sites)]
    simpa only [pow_unit] using (k.down_inf_source N).trans (k.down_off (by sites))
  have := k.dist_down_le (On.compl (on' (oB z)) dis) (On.compl (on' oN') dis)
  rw [eq, φ.dist_pack (On.indep_compl (on (oB z)) oΦ) (On.indep_compl (on oN') oΦ), r, rk_bot, sub_zero, div_div_div_cancel_right₀ n.ne'] at this
  grw [this, div_add' _ _ _ p.ne']; gcongr
  refine (dist_triangle _ ((A z ⊔ N.pow ι) ⊓ C) _).trans (add_le_add ((dist_inf_inf ..).trans (by simp)) ?_)
  have f {X} (x : On S X) := excess_inf_pow_sup_pow (On.inr oC) (On.inl x) (Class.top _) (show On (S ∪ U)ᶜ N by sites)
  have e₀ := f (Class.bot _); have e₁ := f (o z)
  simp only [pow_top, inf_top_eq, top_inf_eq, bot_sup_eq, bot_inf_eq, excess_eq_rank_sub_rank_inf₂, rk_bot, rk_top, Nat.card_unique, Nat.cast_one, inf_comm C] at e₀ e₁
  rw [dist_comm, dist_of_le (inf_le_inf_right _ le_sup_right)]
  linarith [mul_nonneg (rk_nonneg (A z ⊓ C)) (rk_nonneg N), inf_comm C _ ▸ h]

namespace Height
variable (H : Height 𝓕) (n : 𝓕.Fn N) (cR : R.Countable) (oN : ∀ z, On R (N z))
include n cR oN

theorem times [Nonempty ι] (a : 𝓕.Fn A) (cS : S.Countable) (d : Disjoint R S) (o : ∀ z, On S (A z)) (g : On S Γ) :
    (rank (Γ ⊔ A ·) - rank A) * H.ht N ≤ H.ht fun z => (A z ⊔ (N z).pow ι) ⊓ Γ := by
  obtain p | p := le_or_gt (rank (Γ ⊔ A ·) - rank A) 0
  · exact (mul_nonpos_of_nonpos_of_nonneg p (H.nonneg n)).trans (H.nonneg (by fun_prop))
  refine (le_div_iff₀' p).1 (H.closed n fun η q => ?_)
  obtain ⟨D, h⟩ := exists_down a cS cR d o g p rfl q
  obtain ⟨f, l, near⟩ := h _ (a.sup n.pow) fun z => Class.sup _ (On.inl (o z)) (Class.pow _ (On.inr (oN z)))
  exact ⟨_, f, near.mono fun z h => by simpa using h _ (oN z), le_add_of_le_of_nonneg (l _) q.le⟩

theorem sup_le (t : 𝓕.Fn T) (o : ∀ z, On Rᶜ (T z)) : H.ht (fun z => N z ⊔ T z) ≤ corank T * H.ht N + H.ht T := by
  refine H.closed (n.sup t) fun η q => ?_
  obtain ⟨C, -, oC, r, near⟩ := t.exists_general (half_pos q) cR o (Class.top _)
  replace r : rk C = 1 - rank T := by simpa using r
  refine ⟨fun z => N z ⊓ C.pow _ ⊔ T z, by fun_prop, ?_, by grw [H.sup (by fun_prop) t, H.inf_pow n cR oN oC, r, ← q.le, add_zero, corank]⟩
  filter_upwards [near, t.near (half_pos q)] with z a b
  rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 (sup_le_sup_right inf_le_left _), zero_add, excess_sup_eq_add, excess_eq_zero₂.2 le_sup_right, zero_add, pow_unit]
  refine (excess_mono₃ (inf_top_eq _).ge (d := N z ⊓ (C ⊔ T z)) ?_).trans ((excess_inf_inf ..).trans ?_)
  · rw [Indep.inf_sup (On.indep_compl (oN z) oC) (On.indep_compl (oN z) (o z))]; exact le_sup_of_le_right (sup_le_sup_left inf_le_right _)
  · simp only [excess_self₃, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one]
    linarith [rk_sup_add_inf C (T z), neg_le_of_abs_le b]

end Height
end RankTwoForms.Leaf.Base
