import Gln.GaussianModel.RankTwo.Congruence.Counting.Defs
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullAtDepth
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset
variable {K : Lin} [Tensor K] {P : Type} {w : Weight P} {V : Block K P} {A I : P → K.Sub Unit} {S : Set Site} {Λ r v θ e j g : ℝ}

theorem Count.mean_rank_mul {X : Samp K P} (h : X.HasRank w v) {f : P → ℝ} (b : Bdd f) : (w fun z => X.rank z * f z) = v * w f := by
  obtain ⟨C, c⟩ := id b
  rw [← sub_eq_zero, ← w.const_mul, ← w.map_sub, ← abs_nonpos_iff]
  refine (w.abs_le.trans (w.mono (g := fun z => |X.rank z - v| * C) fun z => by grw [← sub_mul, abs_mul, c z])).trans ?_
  rw [w.mul_const, Samp.hasRank_iff.1 h, zero_mul]

theorem Block.Fine.restrict (h : V.Fine w Λ) (s : Set P) : V.Fine (w.restrict s) Λ := { h with hasRank := h.hasRank.restrict s }

theorem Block.rank_sys (z) : V.sys.rank z = 1 - rk (V.kernel z) := by simp [sys, exc]

variable [ValuedField K] {M Y Z : K.Mod Unit}

theorem Count.len_sup_sub (Y Z : K.Mod Unit) (Q : K.Sub Unit) (v : Y ≲ Z := by within) (a : Apart (sub Q) Y := by sites)
    (b : Apart (sub Q) Z := by sites) : len Y (Z ⊔ sub Q) = (1 - rk Q) * len Y Z := by
  have h := len_split (Y := Y ⊔ Z) (sub Q) le_sup_right
  have k := len_mul_right (lat Q) (Y ⊔ Z) Z
  rw [lat_mul, lat_mul, inf_comm, inf_comm _ Z, len_inf_of_le inf_le_right, len_sup, fibreRank_eq₂ _, span_lat] at k
  rw [len_sup, len_sup_of_le le_sup_left] at h
  linarith

theorem Count.witnessed_of_perm {σ} : Witnessed w M A (fun z => perm σ (I z)) θ e j g → Witnessed w M A I θ e j g := fun ⟨W, n, h⟩ =>
  have im (l) : ⇑(W.copy l * σ) '' (σ ⁻¹' W.sites) = W.copy l '' W.sites := by rw [Equiv.Perm.coe_mul, Set.image_comp, σ.image_preimage]
  ⟨⟨W.length, W.Z, W.le, σ ⁻¹' W.sites, W.countable.preimage σ.injective, fun z => on_perm.1 (W.on_block z), (W.copy · * σ), fun l => im l ▸ W.lies l,
    fun l => im l ▸ W.on_kernel l, fun l => im l ▸ W.lies_base l⟩, n, by simp only [Witness.gain, perm_mul]; exact h⟩

namespace Block.Off

theorem of_compl [HasLim A] (m : Lies S M) (a : ∀ z, On S (A z)) (i : ∀ z, On Sᶜ (V.kernel z)) : V.Off M A := by
  obtain ⟨R, l, r, m⟩ := Lies.exists_countable m
  obtain ⟨R', l', r', -, a⟩ := exists_countable_sites (Class.top _) a
  obtain ⟨T, k, t, -, i⟩ := exists_countable_sites (Class.top _) i
  exact ⟨R ∪ R', T, r.union r', t, by sites, Lies.inl m, fun z => On.inr (a z), i⟩

variable (o : V.Off M A)
include o

theorem hasLim : HasLim A := let ⟨_, _, s, _, _, _, a, _⟩ := o.out; .of_on s a

theorem sample_eq : sampledSystem₂ (span M) (fun z => A z ⊔ V.kernel z) = sampledSystem₂ (span M) A * V.sys := by
  obtain ⟨S, T, -, -, d, m, a, i⟩ := o.out
  have := o.hasLim
  rw [sys, sampled_mul_of_disjoint d (Lies.span m) a (Class.top _) i, inf_top_eq]

theorem witnessed (r : V.sys.HasRank w v) (v0 : 0 ≤ v) (h : Witnessed w M A I θ e j g) :
    Witnessed w M (fun z => A z ⊔ V.kernel z) I θ e j (v * g) := by
  obtain ⟨S, T, s, t, d, m, a, i⟩ := o.out
  obtain ⟨W, n, h⟩ := h
  obtain ⟨U, u, k⟩ := exists_lies_family W.Z
  obtain ⟨σ, f, q⟩ := GaussianFoundations.exists_copy s t (s.union (u.union (Set.countable_iUnion fun l => W.countable.image (W.copy l)))) d
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at q
  obtain ⟨q₁, q₂, q₃⟩ := q
  have eM : move σ⁻¹ M = M := by rw [← move_inj (g := σ), move_move_inv, Lies.fixed m f]
  have eA (z) : perm σ (A z) = A z := On.fixed (a z) f
  have im (l) : (⇑(σ⁻¹ * W.copy l) '' W.sites)ᶜ = ⇑σ⁻¹ '' (W.copy l '' W.sites)ᶜ := by rw [Equiv.image_compl, Equiv.Perm.coe_mul, Set.image_comp]
  let W' : Witness M (fun z => A z ⊔ V.kernel z) I θ := ⟨W.length, fun l => move σ⁻¹ (W.Z l), fun l => by grw [W.le l, move_twist, eM], W.sites,
    W.countable, W.on_block, fun l => σ⁻¹ * W.copy l, fun l => im l ▸ Lies.image (W.lies l) _, fun l z => by
      rw [im, ← perm_inv_perm σ (_ ⊔ _), on_image_perm, Hom.map_sup, eA]
      exact Class.sup _ (W.on_kernel l z) (On.compl (On.image (i z) σ) (q₃ l)),
    fun l => by simpa only [im, eM] using Lies.image (W.lies_base l) σ⁻¹⟩
  have b (l) : W.lattice ≲ W.without e l :=
    Within.trans_le (.sup .rfl (finsetSup_within_iff.2 fun i _ => by within [W.le i])) (le_sup_of_le_left le_sup_left)
  have this (z) : W'.gain e (A z ⊔ V.kernel z) (I z) = V.sys.rank z * W.gain e (A z) (I z) := by
    rw [Witness.gain, Witness.gain, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have k₁ : Lies (S ∪ U) W.lattice := Class.sup _ (Lies.inl m) (Class.finsetSup _ fun l _ => Lies.inr (k l))
    have k₂ : Lies (S ∪ U) (W.without e l) :=
      Class.sup _ (Class.sup _ (Lies.inl m) (Class.finsetSup _ fun l _ => Lies.inr (k l))) (Lies.inr (Lies.twist (k l) _))
    have := b l; have := a z; have := i z; have := W.on_block z; have := q₃ l
    rw [← mul_div_assoc, rank_sys, ← (perm σ).rk_eq (V.kernel z), ← Count.len_sup_sub _ _ _, ← len_move σ]
    simp [W', Witness.lattice, Witness.without, Lies.fixed m f, eA, perm_mul]
    congr 2; order
  refine ⟨W', n, ?_⟩
  simp only [this]
  rw [Count.mean_rank_mul r (f := fun z => W.gain e (A z) (I z)) (.sum _ fun l => (bdd_len _ _ (WithinAll.const (b l)).sup_left).div_const _)]
  gcongr

end Block.Off
end RankTwoForms.Congruence
