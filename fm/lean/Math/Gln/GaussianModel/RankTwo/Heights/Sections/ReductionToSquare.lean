import Gln.GaussianModel.RankTwo.Heights.Sections.Basic
import Gln.GaussianModel.RankTwo.Heights.Sections.SquareHypotheses

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Sections

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {𝒮 : Sizes S j} {𝓛 : Legs S j} {ι : Type} [Finite ι] {T U : Set Site} {C M M' v δ η ε ε' τ : ℝ}

theorem Sections.bdd_excMod (𝓛 : Legs S j) (θ : ℝ) (X Y : E.Sub ι) : Bdd fun u => excMod θ (𝓛.emb u X) (𝓛.emb u Y) :=
  (bdd_len_lat _ (fun _ => sub _) θ).div_const θ

theorem Sections.exists_unpacking {N : E.Sub ι} {Φ : E.Sub (ι ⊕ Unit)} (n : 𝒮.neutral N) (k : 𝒮.neutral Φ) (p : IsPacking Φ) :
    ∃ R : E.Sub (Unit ⊕ ι), 𝒮.neutral R ∧ R.map .fst = ⊤ ∧ R.comap .inr = ⊥ ∧ (∀ Γ, R.relImage Γ ≤ N) ∧
      ∀ {L} (φ : Hom E L) {X}, X ≤ φ N → (φ R).relImage (pack (φ Φ) X) = X ⊓ (packBase (φ Φ)).pow ι := by
  obtain ⟨D, d, c⟩ := 𝒮.neutral_isRich.exists_isCompl (𝒮.const_compatibility N)
  have e {L : Lin} (N D X : L.Sub ι) : (N.comap .snd ⊓ D.comap (.fst - .snd)).relImage X = (X ⊔ D) ⊓ N := by
    ext y
    simp only [mem_relImage, Lin.Sub.Rel, mem_inf, mem_comap, mem_sup]
    constructor
    · rintro ⟨x, a, b, c⟩; exact ⟨⟨x, a, y - x, by simpa using neg_mem c, by simp⟩, by simpa using b⟩
    · rintro ⟨⟨x, a, z, b, rfl⟩, c⟩; exact ⟨x, a, by simpa [← Pi.add_def] using c, by simpa [← Pi.add_def] using neg_mem b⟩
  have f {L : Lin} (Φ : L.Sub (ι ⊕ Unit)) (Y) : Φ.relPreimage Y = unpack Φ Y := by rw [relPreimage, unpack, inf_comm]
  refine ⟨(N.comap .snd ⊓ D.comap (.fst - .snd)).relComp Φ.relSymm, by unfold relComp relSymm; in_class, ?_, ?_, by simp [e], fun φ X l => ?_⟩
  · refine top_unique fun y _ => ?_
    obtain ⟨x, m⟩ := p.packs.target y
    obtain ⟨a, u, b, w, rfl⟩ := mem_sup.1 (c.sup_eq_top ▸ mem_top : x ∈ N ⊔ D)
    exact mem_map_fst.2 ⟨a, rel_relComp.2 ⟨a + b, rel_relSymm.2 m, by simp [Lin.Sub.Rel, u, w, ← Pi.add_def]⟩⟩
  · simp [← relImage_bot, e, f, p.packs.unpack_bot, c.symm.inf_eq_bot]
  · simp only [Hom.map_relComp, Hom.map_inf, Hom.map_comap, Hom.map_relSymm, relImage_relComp, relImage_relSymm, e, f, (p.hom φ).packs.unpack_pack]
    rw [sup_inf_assoc_of_le _ (inf_le_left.trans l), ← Hom.map_inf, c.symm.inf_eq_bot]
    simp

namespace Legs.RawSections
variable (h : 𝓛.RawSections C)
include h

theorem fills_unit {A : E.Sub Unit} (s : 𝓛.BothSizesLeCost (η * v) A) (a : On U A) (c : U.Countable) (d : 0 < δ) (l : δ ≤ v) (m : v ≤ M) (n : 0 < η) (e : 0 < ε) :
    ∃ T Z Γ, Disjoint U T ∧ 𝓛.Scalar T (9 * C * (M * v / δ)) Z ∧ 𝓛.Sized 1 ((1 - rk Z) * (9 * C * v)) (Fun.const E Z) ∧
      𝓛.neutral Γ ∧ 𝓛.Obeys T Z M ε Γ A ∧ 𝓛.Fills Z δ η Γ A := by
  have v0 := d.trans_le l
  have m0 := v0.trans_le m
  obtain ⟨T, Z, Γ, t, z, w, g, o, f⟩ := h.fills (v := 3 * v) (M := 3 * M) (ε := min ε (η / 6)) s a c (by positivity) d (by linarith) (by linarith)
    (by positivity)
  have r := z.pos
  have := Heights.Sections.bdd_excMod 𝓛 δ Γ Z
  have i : Indep A Z := On.indep a z.on_sites t
  have k : 𝓛.MeanLe (fun u => exc (Γ ⊔ A) Z - excMod δ (𝓛.emb u Γ) (𝓛.emb u Z)) ((1 - rk Z) * η) := fun mean u => by
    have := u.isMean
    have a := o.excess_le_of_bothSizesLe (X := A) (by sites) s
    have b := exc_pow_eq_rk_mul_one_sub i
    have c : η * v / (3 * v) = η / 3 := by field_simp
    have d : η * v / (3 * M) ≤ η * v / (3 * v) := by gcongr
    simp only [pow_unit, excess_self₃] at a b
    simp only [Weight.map_sub, Weight.const, Weight.IsMean.mass_eq]
    rw [show exc (Γ ⊔ A) Z = exc Γ (A ⊔ Z) + exc A Z by simp [exc, sup_assoc]]
    linear_combination a + b + f mean u + (1 - rk Z) * (d + 2 * c + 2 * min_le_right ε (η / 6))
  refine ⟨T, Z, Γ, t, z.mono (le_of_eq (by ring)), w.mono (by gcongr _ * ?_; nlinarith [h.one_le]), g, o.mono m0 (by linarith) (min_le_left ..), ?_,
    fun {θ} q => ?_⟩
  · obtain ⟨mean, u⟩ := exists_isUniform 𝓛.lt
    have := u.isMean
    refine le_trans (mean.const_le fun u => ?_) (k mean u)
    have := reducedExcess_le_excess (𝓛.emb u Γ) (𝓛.emb u Z) d
    rw [(𝓛.emb u).excess_hom_eq] at this
    simp only [exc, pow_unit, sup_assoc, sup_left_comm A] at this ⊢
    linarith
  · have p := d.trans_le q
    refine ((k.const_mul p.le).mono fun u => ?_).of_le (le_of_eq (by ring))
    rw [embeddedLattice, pow_unit]
    refine (len_fill_le p ..).trans ?_
    rw [← Hom.map_sup, (𝓛.emb u).excess_hom_eq]
    gcongr

theorem fills_index {N A : E.Sub ι} (k : 𝓛.neutral N) (i : A ≤ N) (s : 𝓛.BothSizesLeCost (η * v) A) (oN : On U N) (a : On U A) (c : U.Countable) (d : 0 < δ)
    (l : δ ≤ v) (m : v ≤ M) (n : 0 < η) (e : 0 < ε) :
    ∃ T Z Γ, Disjoint U T ∧ 𝓛.Scalar T (9 * C * (M * v / δ)) Z ∧ 𝓛.Sized 1 ((1 - rk Z) * (9 * C * v)) (Fun.const E Z) ∧
      𝓛.neutral Γ ∧ Γ ≤ N ∧ 𝓛.Obeys T Z M ε Γ A ∧ 𝓛.Fills Z δ η Γ A := by
  have v0 := d.trans_le l
  have m0 := v0.trans_le m
  have c0 := one_pos.trans_le h.one_le
  cases isEmpty_or_nonempty ι
  · obtain rfl : A = N := i.antisymm fun x _ => Subsingleton.elim 0 x ▸ zero_mem _
    refine ⟨∅, ⊥, A, by simp, .bot (by positivity), ((𝓛.of_neutral (Class.bot _) 1).mono (by simp; positivity)), k, i, fun B b _ s => ?_, by simp [n.le],
      fun {θ} q => ((MeanLe.const 0).mono fun u => (len_of_le (by simp [embeddedLattice])).le).of_le (by have := d.trans_le q; simp; positivity)⟩
    simp
    linarith [exc_nonneg (Fun.const E A) B, div_nonneg s.nonneg m0.le]
  obtain ⟨Φ, p, kΦ, oΦ⟩ := 𝓛.neutral_isRich.ample.exists_packing ι c
  set Q := packBase Φ with hQ
  have kQ : 𝓛.neutral Q := Class.packBase _ kΦ
  have q : 0 < rk Q := by rw [p.rk_base]; simp
  obtain ⟨D, kD, oD, co⟩ := 𝓛.neutral_isRich.exists_isCompl_off (𝓛.const_compatibility Q) c (Class.packBase _ oΦ)
  obtain ⟨W, cW, dW, oΦ, oD⟩ : ∃ W : Set Site, W.Countable ∧ Disjoint U W ∧ On W Φ ∧ On W D := by
    obtain ⟨W, w, x, y⟩ := Site.exists_large ((eventually_on Φ).and (eventually_on D))
    exact ⟨W \ U, w.mono Set.sdiff_subset, by sites, by sites, by sites⟩
  have oQ : On W Q := Class.packBase _ oΦ
  have rD : 1 - rk D = rk Q := by have := rk_sup_add_inf Q D; simp [co.sup_eq_top, co.inf_eq_bot] at this; linarith
  have sD : 𝓛.Scalar W 0 D := ⟨cW, oD, by linarith, by simpa using Sizes.BothSizesLeCost.neutral kD⟩
  obtain ⟨R, kR, tot, fu, le, key⟩ := exists_unpacking k kΦ p
  obtain ⟨V, cV, oR⟩ := Site.exists_large (eventually_on R)
  have pk {L : Lin} (Φ : L.Sub (ι ⊕ Unit)) (X) : pack Φ X = Φ.relImage X := by rw [relImage, pack, inf_comm]
  have p' := p.hom (Fun.const E).toHom
  have size {i b} {B : (Fun E).Sub ι} (s : 𝓛.Sized i b B) (o : On Wᶜ B) : 𝓛.Sized i (rk Q * b) (pack (Fun.const E Φ) B) := by
    rw [← p'.packs.pack_inf_base, pk]
    simpa [Q] using (s.inf_pow_neutral kQ o (by sites)).relImage (𝓛.of_neutral kΦ i)
  obtain ⟨T, Z, Γ, t, z, w, g, o, f⟩ := h.fills_unit (A := pack Φ A) (U := U ∪ W ∪ V) (η := rk Q * η) (ε := rk Q * ε)
    (fun i => by simpa [mul_assoc] using size (s i) (by simp; sites)) (by sites) ((c.union cW).union cV) d l m (by positivity) (by positivity)
  have oZ := z.on_sites
  have dT : Disjoint T W := by sites
  have iR : Indep R Z := by sites
  have r := z.rk_sup sD dT
  rw [rD] at r
  have push {L} (φ : Hom E L) {X} (l : X ≤ φ N) : (φ R).relImage (pack (φ Φ) X ⊔ (φ Z).pow Unit) ≤ X ⊔ (φ (Z ⊔ D)).pow ι :=
    (relImage_sup_of_total (by simp [← Hom.map_map, tot]) ..).trans (sup_le_sup ((key φ l).trans_le inf_le_left)
      (le_trans (by simpa using φ.mono (relImage_pow_le fu iR)) (by gcongr; exact le_sup_left : (φ Z).pow ι ≤ _)))
  refine ⟨T ∪ W, Z ⊔ D, R.relImage Γ, by sites, by simpa using z.sup sD dT, ?_, Class.relImage _ kR g, le Γ, fun B b oB s => ?_, ?_, fun {θ} q => ?_⟩
  · convert w.sup_pow (T := T) (𝓛.of_neutral kD 1) (by simpa) (by simp; sites) using 1
    · simp [r, rD]; ring
    · simp
  · have ⟨o₁, o₂, o₃⟩ : On U (Fun.const E N) ∧ On U (Fun.const E A) ∧ On W (Fun.const E Φ) := by simp [oN, a, oΦ]
    have x := o (B := pack (Fun.const E Φ) (Fun.const E N ⊓ B)) (by sites) (size (s.neutral_inf k) (by sites))
    rw [Hom.map_pack, p'.packs.excess_pack_eq_mul_rank (Indep.base (by sites)) (Indep.base (by sites)), ← Hom.map_packBase, (Fun.const E).rk_eq,
      show exc (Fun.const E A) (Fun.const E N ⊓ B) = exc (Fun.const E A) B by simp only [excess_eq_rank_sub_rank_inf₂, ← inf_assoc, ← Hom.map_inf, inf_of_le_left i]] at x
    rw [r, Hom.map_relImage]
    refine ((excess_mono₃ le_rfl (push (Fun.const E).toHom inf_le_left |>.trans (sup_le_sup_right inf_le_right _))).trans (exc_relImage_le₂ ..)).trans ?_
    rw [excess_self₃]
    linear_combination x
  · have x : A ≤ R.relImage (pack Φ A) ⊔ D.pow ι := by
      erw [key (.id E) i]
      refine le_trans ?_ (sup_le_sup_left (inf_le_right (a := A)) _)
      exact ((inf_pow_sup (Q := Q) (by sites) (by sites)).symm.trans (by simp [co.sup_eq_top])).ge
    have y : R.relImage (Γ ⊔ Z.pow Unit) ⊔ D.pow ι ≤ R.relImage Γ ⊔ (Z ⊔ D).pow ι := by
      grw [relImage_sup_of_total tot, relImage_pow_le fu iR, sup_assoc, pow_sup]
    grw [x, ← y, excess_sup_sup, exc_relImage_le₂, f.generic, r]
    simp [mul_assoc]
  · refine ((f.mean q).mono fun u => ?_).of_le (by rw [r]; linarith)
    have ⟨o₁, o₂, o₃⟩ : On U (𝓛.emb u A) ∧ On W (𝓛.emb u Q) ∧ On W (𝓛.emb u D) := by simp [a, oQ, oD]
    have x : lat (𝓛.emb u A) ≤ (sub (𝓛.emb u R)).relImage (lat (𝓛.emb u (pack Φ A))) ⊔ (sub (𝓛.emb u D)).pow ι := calc
      _ = (lat (𝓛.emb u Q) ⊔ lat (𝓛.emb u D)) • lat (𝓛.emb u A) := by
        rw [← 𝓛.lat_sup_neutral kQ kD, ← Hom.map_sup, co.sup_eq_top]; simp
      _ ≤ _ := by
        rw [sup_smul_eq, lat_smul, lat_smul]
        refine sup_le_sup ?_ inf_le_right
        have := key (sub.comp (𝓛.emb u).toHom) (X := lat (𝓛.emb u A)) (by simpa using (𝓛.emb u).mono i)
        rw [hQ, Hom.map_packBase, Hom.map_packBase]
        refine this.ge.trans (relImage_mono le_rfl ?_)
        rw [pk, pk, Hom.map_relImage]
        exact relImage_lat_le (by rw [← relImage_bot, ← pk, (p.hom _).packs.pack_bot]) (𝓛.lat_map_neutral kΦ ..) _
    have y : (sub (𝓛.emb u R)).relImage (𝓛.embeddedLattice Z Γ u ⊔ ball θ) ⊔ (sub (𝓛.emb u D)).pow ι ≤ 𝓛.embeddedLattice (Z ⊔ D) (R.relImage Γ) u ⊔ ball θ := by
      grw [𝓛.relImage_relationLattice_le kR tot fu iR]
      simp only [embeddedLattice, Hom.map_sup, pow_sup, Lax.map_pow]
      exact le_of_eq (by ac_rfl)
    exact (len_mono x y).trans ((len_sup_right _ _ _).trans (len_relImage_le _ _ _))

theorem sections : 𝓛.Sections (9 * C) where
  one_le := by linarith [h.one_le]
  fills {ι _ N A U V δ v M η ε} k i s oN a u c d l m n e := by
    obtain ⟨T, Z, Γ, t, z, w, g, le, o, f⟩ := h.fills_index k i s (On.mono oN u) (On.mono a u) c d l m n e
    obtain ⟨W, cW, oΓ⟩ := Site.exists_large (eventually_on Γ)
    have c' : (T ∪ W \ U).Countable := z.countable.union (cW.mono Set.sdiff_subset)
    obtain ⟨p, x, y⟩ := exists_perm_disjoint (A := V \ U) (c.mono u) c' (c.mono Set.sdiff_subset) Set.disjoint_sdiff_left
    have q : p '' U = U := Set.EqOn.image_eq_self x
    have d : Disjoint (p '' U) (p '' (T ∪ W \ U)) := (Set.disjoint_image_iff p.injective).2 (by sites)
    rw [q] at d
    refine ⟨_, perm p Z, perm p Γ, (d.union_left y).mono_left (by simp), (z.of_subset Set.subset_union_left c').perm p, by simpa using w.perm p,
      𝓛.neutral.perm_mem p g, On.fixed oN x ▸ (perm p).mono le, On.copy (by sites) x, On.fixed a x ▸ (o.of_subset Set.subset_union_left).perm p,
      On.fixed a x ▸ f.perm p⟩
  power {V τ ε} c t e := by
    obtain ⟨T, Z, Γ, z, g, m⟩ := h.power (ε := ε / 3) t (by positivity)
    obtain ⟨W, cW, oΓ⟩ := Site.exists_large (eventually_on Γ)
    have c' := z.countable.union cW
    obtain ⟨p, d⟩ := Site.exists_disjoint c' c
    have r := z.pos
    refine ⟨_, _, perm p Γ, d, ((z.of_subset Set.subset_union_left c').perm p).mono (by nlinarith [h.one_le]), 𝓛.neutral.perm_mem p g,
      On.image (On.inr oΓ) p, .perm ⟨fun mean u => ?_, fun {θ} q => ?_⟩ p⟩
    · simp only [← mul_excMod _ _ t, Weight.const_mul]
      linear_combination τ * (m mean u).1 + 2 / 3 * (1 - rk Z) * τ * e
    · have := Heights.Sections.bdd_excMod 𝓛 τ Γ Z; have := Heights.Sections.bdd_excMod 𝓛 (2 * τ) Γ Z
      refine .mono (fun mean u => ?_) (fun u => by simpa [embeddedLattice] using len_power_le t q (𝓛.emb u Γ) (𝓛.emb u Z)) (bdd_len (fun _ => le_rfl) fun _ => le_sup_right)
      have := u.isMean
      simp only [Weight.const_mul, Weight.map_add, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq]
      linear_combination θ * ((m mean u).1 + 2 * (m mean u).2)

end Legs.RawSections
end RankTwoForms.Heights
