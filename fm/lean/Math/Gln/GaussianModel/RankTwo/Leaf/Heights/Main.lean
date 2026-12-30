import Gln.GaussianModel.RankTwo.Leaf.Heights.HeightConstruction
import Gln.GaussianModel.RankTwo.Leaf.Heights.ProductApproximation
import Gln.GaussianModel.RankTwo.Leaf.Heights.NormalBasisApproximation

noncomputable section
namespace RankTwoForms.Leaf.Base
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset Functions

variable {τ : Scale} {F : Lin} [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {A : Pt → F.Sub ι} {B : Pt → F.Sub κ} {S : Set Site}

theorem exists_countable (a : 𝓕.Fn A) (o : ∀ z, On S (A z)) : ∃ R ⊆ S, R.Countable ∧ ∀ z, On R (A z) :=
  let ⟨_, c, h⟩ := a.exists_on; ⟨_, Set.inter_subset_left, c.mono Set.inter_subset_right, fun z => On.inter (o z) (h z)⟩

def Height.affine (H : Height 𝓕) {k : FldInt} (w : Pt) (n : k ≠ 0) : Height 𝓕 where
  ht A := H.ht fun z => A (dilate k z + w)
  nonneg a := H.nonneg (a.affine w n)
  const := H.const
  le_size h := H.le_size (𝓕.affine w n h)
  submodular a b := H.submodular (a.affine w n) (b.affine w n)
  map f a := H.map f (a.affine w n)
  perm g a := H.perm g (a.affine w n)
  sup_pow a o := H.sup_pow (a.affine w n) fun _ => o _
  closed a h := H.closed (a.affine w n) fun η p => let ⟨_, b, d, l⟩ := h η p; ⟨_, b.affine w n, (tendsto_affine w n).eventually d, l⟩
  twist {_ _ x y _ _ _} a x0 h := a.rank_affine w n ▸ H.twist (a := x * intEmb k) (c := x * w.2 + y) (a.affine w n) (by simp [x0, n, intEmb]) fun z => by
    simpa [mul_add, mul_assoc, add_assoc] using h (dilate k z + w)

theorem Height.poly (H : Height 𝓕) (v : ℕ) {ε} (p : 0 < ε) : H.ht (fun z => 𝒜.zeros v z.2 ε) ≤ ε * v := by
  obtain l | l := le_total ε v
  · have := H.twist (c := 0) (.zeros v p) one_ne_zero (by simp) p.le ⟨l, le_rfl⟩ ⟨le_rfl, l⟩
    simp only [𝒜.polys_self, inf_top_eq, (𝒜.isCompl_zeros p.le l).inf_eq_bot, rank, 𝒜.rk_zeros p.le l, tendsto_const_nhds.limUnder_eq] at this
    linarith [H.const (⊥ : F.Sub (Fin v))]
  · simp only [fun x => bot_unique ((𝒜.zeros_anti (v := v) (x := x) l).trans (rk_eq_zero.1 (by simp [𝒜.rk_zeros])).le)]
    exact (H.const _).trans (by positivity)

variable [Complete F] [IsRich F]

variable (𝓕) in
def ht (A : Pt → F.Sub ι) : ℝ := ⨆ H : Height 𝓕, H.ht A

theorem le_ht (a : 𝓕.Fn A) (H : Height 𝓕) : H.ht A ≤ ht 𝓕 A :=
  le_ciSup (f := fun H : Height 𝓕 => H.ht A) ⟨_, Set.forall_mem_range.2 fun H => H.le_card_mul a.choose_spec⟩ H

theorem Height.mul_unit (H : Height 𝓕) {A N : Pt → F.Sub Unit} {R : Set Site} {h} (a : 𝓕.Fn A) (n : 𝓕.Fn N) (cS : S.Countable) (cR : R.Countable) (d : Disjoint R S)
    (d' : Disjoint 𝒜.sites (S ∪ R)) (oA : ∀ z, On S (A z)) (oN : ∀ z, On R (N z)) (le : ∀ H : Height 𝓕, H.ht A ≤ h) :
    H.ht (fun z => N z ⊔ A z) ≤ corank A * H.ht N + corank N * h := H.closed (n.sup a) fun δ p => by
  have nn := H.nonneg n
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (H.ht N + 2)
  obtain ⟨v, v0, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (h + η)).eventually_le_const p)).exists
  obtain ⟨σ, q, tiny⟩ := exists_pos_mul_lt p (v + 5)
  obtain ⟨M, M0, big⟩ := ((eventually_gt_atTop 0).and (((tendsto_id.const_mul_atTop q).atTop_div_const (r := 8) (by simp)).eventually_gt_atTop
    (v * corank A + a.choose + 1))).exists
  obtain ⟨B, b, near, le⟩ := exists_near (h := v * corank A + (h + η)) a n cS cR d d' oA oN v0 q M0 (thin_of_size a.choose_spec (lt_add_one _)) big
    (few_of_height_le a le (lt_add_of_pos_right _ (half_pos p))) (by linarith)
  rw [add_div, mul_div_cancel_left₀ _ (by positivity)] at near le
  exact ⟨B, b, near.mono fun z h => by nlinarith [v.cast_nonneg (α := ℝ)], by nlinarith [le H, n.corank_le_one]⟩

omit [Complete F] [IsRich F] in
theorem corank_pack {Φ : F.Sub (ι ⊕ Unit)} (φ : IsPacking Φ) (a : 𝓕.Fn A) (i : ∀ z, Indep (A z) Φ) : (corank fun z => pack Φ (A z)) = target A / Nat.card ι := by
  have := φ.nonempty
  rw [corank, rank, ((a.tendsto.div_const _).congr fun z => (φ.rk_pack (i z)).symm).limUnder_eq, target, sub_div, div_self (Nat.cast_pos.2 Nat.card_pos).ne']

theorem Height.mul (H : Height 𝓕) {R : Set Site} {h} (a : 𝓕.Fn A) (b : 𝓕.Fn B) (cS : S.Countable) (cR : R.Countable) (d : Disjoint R S)
    (d' : Disjoint 𝒜.sites (S ∪ R)) (oA : ∀ z, On R (A z)) (oB : ∀ z, On S (B z)) (le : ∀ H : Height 𝓕, H.ht B ≤ h) :
    H.ht (fun z => (A z).left κ ⊔ (B z).right ι) ≤ target B * H.ht A + target A * h := by
  have f := (a.left (κ := κ)).sup b.right
  obtain _ | ⟨⟨i, k⟩⟩ := isEmpty_or_nonempty (ι × κ)
  · refine (H.le_card_mul f.choose_spec).trans ?_
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 b.rank_le_card) (H.nonneg a)) (mul_nonneg (sub_nonneg.2 a.rank_le_card) ((H.nonneg b).trans (le H)))
  have := Nonempty.intro i; have := Nonempty.intro k
  obtain ⟨Φ, φ, -, o⟩ := (rich_top (Ω := F)).ample.exists_packing ι (𝒜.countable.union (cS.union cR))
  obtain ⟨U, dU, cU, oU⟩ := On.exists_countable o
  obtain ⟨Ψ, ψ, -, o⟩ := (rich_top (Ω := F)).ample.exists_packing κ ((𝒜.countable.union (cS.union cR)).union cU)
  obtain ⟨V, dV, cV, oV⟩ := On.exists_countable o
  have iA z : Indep (A z) Φ := by sites [oA z]
  have iB z : Indep (B z) Ψ := by sites [oB z]
  have nι : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  have nκ : (0 : ℝ) < Nat.card κ := Nat.cast_pos.2 Nat.card_pos
  have oB' z := Class.pack _ (On.inr oV) (On.inl (oB z))
  have main := H.mul_unit (h := h / Nat.card κ) ((Fn.const Ψ).pack b) ((Fn.const Φ).pack a) (cS.union cV) (cR.union cU) (by sites) (by sites) oB'
    (fun z => Class.pack _ (On.inr oU) (On.inl (oA z))) fun H => by grw [H.pack b cS oB ψ (by sites), le]
  have i z : Indep Φ (pack Ψ (B z)) := On.indep oU (oB' z) (by sites)
  have e₁ := H.pack (a.sup ((Fn.const Ψ).pack b).pow) (cR.union (cS.union cV)) (fun z => Class.sup _ (On.inl (oA z)) (Class.pow _ (On.inr (oB' z)))) φ (by sites)
  simp only [φ.packs.pack_sup (iA _).base (Indep.base (Class.pow (Apart Φ) (i _).symm)), φ.packs.pack_pow (i _), pow_unit] at e₁
  have oQ : On (R ∪ S)ᶜ (packBase Ψ) := Class.packBase _ (by sites)
  have o₁ z : On (R ∪ S) ((A z).left κ) := Class.left _ (On.inl (oA z))
  have o₂ z : On (R ∪ S) ((B z).right ι) := Class.right _ (On.inr (oB z))
  have e₂ := (H.graded.unpack (packAlong ι Ψ) ⟨(Fn.const (packAlong ι Ψ)).pack f, le_rfl⟩).2
  simp only [(ψ.along ι).unpack_pack] at e₂
  simp only [(ψ.along ι).pack_sup (On.indep_compl (o₁ _) oQ) (On.indep_compl (o₂ _) oQ), ψ.pack_right,
    fun z => ψ.pack_left (On.indep (oA z) oV (by sites)), H.inf_pow f (cR.union cS) (fun z => Class.sup _ (o₁ z) (o₂ z)) oQ, ψ.rk_base] at e₂
  rw [e₁, corank_pack φ a iA, corank_pack ψ b iB, H.pack a cR oA φ (by sites), div_le_iff₀ nι] at main
  exact ((inv_mul_le_iff₀ nκ).1 (e₂.trans main)).trans_eq (by field_simp)

variable (𝓕) in
def heights : Heights 𝓕 where
  ht := ht 𝓕
  nonneg a := Real.iSup_nonneg fun H => H.nonneg a
  const X := le_antisymm (ciSup_le fun H => H.const X) (Real.iSup_nonneg fun H => H.nonneg (.const X))
  le_size h := ciSup_le fun H => H.le_size h
  inf a b := ciSup_le fun H => (H.inf a b).trans (add_le_add (le_ht a H) (le_ht b H))
  map f a := ciSup_le fun H => (H.map f a).trans (le_ht a H)
  comap f a := ciSup_le fun H => (H.comap a f).trans (le_ht a H)
  perm g a := ciSup_le fun H => (H.perm g a).trans_le (le_ht a H)
  affine w n a := ciSup_le fun H => le_ht a (H.affine w n)
  poly v _ p := ciSup_le fun H => H.poly v p
  mul {_ _ _ _ A B S} a b oA oB := ciSup_le fun H => by
    obtain ⟨R, dR, cR, oA⟩ := exists_countable a oA
    obtain ⟨U, dU, cU, oB⟩ := exists_countable b oB
    obtain ⟨g, d⟩ := Site.exists_disjoint (cU.union cR) 𝒜.countable
    have := H.mul (a.perm g) (b.perm g) (cU.image g) (cR.image g) ((Set.disjoint_image_iff g.injective).2 (disjoint_compl_right.mono dR dU))
      (Set.image_union .. ▸ d) (fun z => On.image (oA z) g) (fun z => On.image (oB z) g) fun H => (H.perm g b).trans_le (le_ht b H)
    have nn : 0 ≤ target B := sub_nonneg.2 b.rank_le_card
    grw [← le_ht a H, ← H.perm g (a.left.sup b.right)]
    simpa [target, H.perm g a] using this
  move C η p := by
    obtain ⟨v, v0, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (|C| + η / 2)).eventually_le_const (half_pos p))).exists
    obtain ⟨σ, q, tiny⟩ := exists_pos_mul_lt (half_pos p) (v + 5)
    refine ⟨v, 8 * (v + |C| + η) / σ, fun A n S le a h c o => ?_⟩
    obtain ⟨R, d, cR, oA⟩ := exists_countable a o
    have tn : corank A * n ≤ |C| := by nlinarith [a.corank_nonneg, a.corank_le_one, le_abs_self C, abs_nonneg C]
    have thin := thin_of_bounded (c := corank A * (v + n)) (by simpa only [Nearly, mul_assoc] using h) (lt_add_of_pos_right _ (show 0 < η / 6 by positivity))
    have pos : (0 : ℝ) < v := by simpa
    obtain ⟨B, b, near, le⟩ := exists_near (h := v * corank A + (corank A * n + η / 2)) a (.const ⊥) cR Set.countable_empty (by simp) (by sites) oA (by simp) v0 q
      (by positivity) thin (by rw [mul_div_cancel₀ _ q.ne']; nlinarith [a.corank_le_one]) (thin.directImageSectionBound_of_lt a (lt_add_of_pos_right _ (show 0 < η / 6 by positivity)))
      (by linarith)
    obtain ⟨U, cU, oB⟩ := b.exists_on
    obtain ⟨g, f, new⟩ := exists_perm_disjoint cR cU (𝒜.countable.union c) (by sites)
    refine ⟨_, b.perm g, fun z => On.compl (On.image (oB z) g) new, near.mono fun z h => ?_, ciSup_le fun H => ?_⟩
    · grw [← On.fixed (oA z) f, Emb.dist_eq, dist_comm, ← bot_sup_eq (A z), h, add_div, mul_div_cancel_left₀ _ pos.ne', tn, l]
      nlinarith
    · grw [H.perm g b, le, (H.const _).antisymm (H.nonneg (.const ⊥)), corank.eq_1 fun _ => ⊥, rank_const, rk_bot]
      linarith

theorem counts : (heights 𝓕).Counts := fun A a v M η p => by
  filter_upwards [eventually_comap.1 (few_of_height_le (v := v) (M := M) a (le_ht a) (lt_add_of_pos_right _ p)), eventually_gt_atTop 0] with d h pos
  refine ⟨1 / d / d, by positivity, fun T l ⟨S, R, d₁, d₂, oA, oT⟩ => ?_⟩
  obtain ⟨U, sub, c, o⟩ := exists_countable l.fn oT
  exact h ⟨d, T, l, U, c, by sites, o⟩ rfl fun z => On.compl (oA z) (by dsimp only; sites)

instance : BaseClaim := ⟨fun _ => ⟨_, counts⟩⟩

end RankTwoForms.Leaf.Base
