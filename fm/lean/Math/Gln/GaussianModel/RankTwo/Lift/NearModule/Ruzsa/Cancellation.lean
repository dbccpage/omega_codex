import Gln.GaussianModel.RankTwo.Heights.Basic
import Gln.GaussianModel.RankTwo.Lift.FixedFrame.Basic
import Gln.GaussianModel.RankTwo.Foundations.Cuts.LatticeCuts
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Packing

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Heights Set ValuedField Fixed Lin.Sub

def Cancels {K : Lin} [Tensor K] [ValuedField K] (U : Set Site) (w : ℝ) (Y Y' : K.Sub Unit) : Prop :=
  ∀ ⦃Γ J⦄, On U Γ → Lies U J → lat Y ≲ J → len (lat Y' ⊓ sub Γ) J = len (lat Y ⊓ sub Γ) J / w

theorem left_eq_pow {L : Lin} {ι : Type} [Finite ι] (X : L.Sub Unit) : X.left ι = X.pow _ := by ext; simp [Unique.forall_iff]

theorem len_pack {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {Φ : K.Sub (ι ⊕ Unit)} {Y : K.Sub Unit} {I J : K.Mod Unit} {U} (p : IsPacking Φ)
    (c : Hall.Unimodular Φ) (l : Y ≤ packBase Φ) (o : On Uᶜ Φ) (i : Lies U I) (j : Lies U J) (w : sub Y ⊓ I ≲ J) :
    len (sub (pack (packAlong Unit Φ) (Y.left ι)) ⊓ I) J = Nat.card ι * len (sub Y ⊓ I) J := by
  have h := Hall.len_packed' p ((sub Y ⊓ I).left ι) (J.left ι) w.left
  rw [← left_eq_pow, ← left_inf, inf_eq_left.2 (inf_le_of_left_le (sub.mono l)), len_left _ _ w] at h
  rw [← h, Hall.packed_left (Y := J) p c, left_inf, Hall.packed, ((p.hom sub).along Unit).pack_inf, ← Hall.packed.eq_1 Φ (I.left ι),
    Hall.packed_left (Y := I) p c]
  simp

variable {Ω E : Lin} [Tensor E] [Complete E]

theorem exists_packing_on {k : SubField E} (rich : k.Rich) {n} {U : Set Site} {W : E.Sub Unit} (c : U.Countable) (m : k W) (o : On Uᶜ W) (r : (n + 1 : ℕ) * rk W = 1) :
    ∃ Φ : E.Sub (Fin (n + 1) ⊕ Unit), k Φ ∧ IsPacking Φ ∧ On Uᶜ Φ ∧ packBase Φ = W := by
  obtain ⟨Φ, m, h⟩ := rich.exists_graphIso (E' := ⊥) (E := W.pow (Fin (n + 1))) (F' := ⊥) (F := (⊤ : E.Sub Unit)) k.bot (k.pow m) k.bot k.top bot_le bot_le
    (by simpa [rk_bot] using r)
  have p : IsPacking Φ := by
    refine ⟨⟨W, h.source⟩, h.target, ?_, ?_⟩ <;> rw [← rk_eq_zero]
    · have := rk_map_fst_add Φ; rw [h.slack, rk_bot] at this; linarith [rk_exact .fst Φ]
    · have := rk_map_snd_add Φ; rw [h.kernel, rk_bot] at this; linarith [rk_exact .snd Φ]
  obtain ⟨g, f, q⟩ := exists_perm_off c o Φ
  exact ⟨_, k.perm_mem g m, p.perm g, q, by rw [← Hom.map_packBase, show packBase Φ = W by rw [packBase, h.source]; ext; simp, f]⟩

variable [Tensor Ω] [Complete Ω] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j} {ε H κ : ℝ} {T : Form 𝓛} {Q U : Set Site} {W Y : E.Sub Unit}

theorem exists_cancels (h : IsLift ε H κ T Q W Y) (t : T.Valid) (c : U.Countable) (d : Disjoint U Q) (d' : Disjoint U T.sites) :
    ∃ Y' ≤ T.N, On Uᶜ Y' ∧ 𝓛.BothSizesLeCost H Y' ∧ rk Y' = rk Y / rk W ∧ ∀ u, Cancels (U ∪ T.sites) (rk W) (𝓛.emb u Y) (𝓛.emb u Y') := by
  have w0 := h.pos; have oY := h.on_sites; have := h.spectator_on; have := h.disjoint; have := t.source_on
  obtain ⟨n, big⟩ := exists_nat_ge (1 / rk W); rw [div_le_iff₀ w0] at big
  obtain ⟨Z, z, oZ, r⟩ := 𝓛.neutral_isRich.ample.exists_rk ((c.union t.countable).union h.countable) (t := (((n : ℝ) + 1) * rk W)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨Φ, φ, p, oΦ, base⟩ := exists_packing_on 𝓛.neutral_isRich (n := n) (c.union t.countable) (Class.inf _ h.neutral z) (by sites)
    (by rw [Indep.rk_inf (by sites), r]; push_cast; field_simp)
  have le : Y ⊓ Z ≤ packBase Φ := base ▸ inf_le_inf_right _ (h.le.trans inf_le_right)
  refine ⟨pack (packAlong Unit Φ) ((Y ⊓ Z).left _), ?_, Class.pack _ (Class.packAlong _ (by sites)) (by sites), ?_, ?_, fun u Γ J g o w => ?_⟩
  · grw [inf_le_left, h.le, inf_le_left, left_eq_pow, (p.along Unit).pack_pow ((On.indep_compl (On.inr t.source_on) (Class.packAlong _ oΦ)).symm), pow_unit]
  · have k := (h.costs.inf_pow_neutral z oY (by sites)).left (Fin (n + 1))
    rw [pow_unit] at k
    exact (((Sizes.BothSizesLeCost.neutral (Class.packAlong _ φ)).inf (k.comap _)).map _).mono (le_of_eq (by simp [r]; field_simp))
  · rw [← (p.along Unit).rk_unpack, (p.along Unit).unpack_pack, left_eq_pow, inf_eq_left.2 (pow_mono le), rk_pow, Indep.rk_inf (by sites), r]
    simp; field_simp
  have oY := (𝓛.emb u).on oY; have oZ := (𝓛.emb u).on oZ
  have k := len_pack (Y := 𝓛.emb u (Y ⊓ Z)) (I := ball 0 ⊓ sub Γ) (J := J) (p.hom (𝓛.emb u).toHom)
    (Hall.Neutral.unimodular (fun _ _ _ _ a b => by simpa [𝓛.emb_neutral u a, 𝓛.emb_neutral u b] using 𝓛.red_sup a b) φ)
    (((𝓛.emb u).mono le).trans_eq (Hom.map_packBase _)) ((𝓛.emb u).on oΦ) (by sites) o (by simp only [Hom.map_inf]; within)
  conv_rhs at k => rw [Hom.map_inf, Hom.map_inf, inf_right_comm, ← inf_assoc, ← lat]
  rw [len_inf_apart (Y := lat _ ⊓ _), (𝓛.emb u).rk_eq, r, ← inf_assoc] at k
  simp only [Hom.map_pack, Hom.map_packAlong, Lax.map_left]
  exact k.trans (by simp; field_simp)

end RankTwoForms.Lift.Near
