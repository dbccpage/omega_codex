import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.FlatFrames
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.NeutralAutomorphism

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms.Slopes SteinbergRankThree.Constants.Small Lin.Sub Filter Topology

variable {L L' L'' : Lin} [World L] [World L'] [World L''] {A : L.Sub Unit} {B : L'.Sub Unit} {P : Pad L} {Q : Pad L'} {x y ε δ η : ℝ}

structure HasFewerSections (A : L.Sub Unit) (B : L'.Sub Unit) : Prop where
  bdl : Bdl B
  rk_eq : rk B = rk A
  ht_eq : ht B = ht A
  sub (w) : h0 ⊥ B w ≤ h0 ⊥ A w
  quot (w) : h0 B ⊤ w ≤ h0 A ⊤ w

theorem subquotient_top_of_bundle₂ (b : Bdl A) : IsSubbundlePair A ⊤ := ⟨b, Class.top _, le_top⟩

omit [World L] in
theorem turn_unit {T} : turn T A = pack T A := by ext; simp [mem_turn, mem_pack, Unique.forall_iff]

namespace HasFewerSections

theorem trans {C : L''.Sub Unit} (s : HasFewerSections A B) (t : HasFewerSections B C) : HasFewerSections A C :=
  ⟨t.bdl, t.rk_eq.trans s.rk_eq, t.ht_eq.trans s.ht_eq, fun w => (t.sub w).trans (s.sub w), fun w => (t.quot w).trans (s.quot w)⟩

theorem of_forall (b : Bdl B) (H : ∀ X, Bdl X → ∃ Y, Bdl Y ∧ rk X = rk Y ∧ ht X = ht Y ∧ (X ≤ B → Y ≤ A) ∧ (B ≤ X → A ≤ Y)) : HasFewerSections A B := by
  obtain ⟨Y, a, r, h, l, g⟩ := H B b
  obtain rfl := (l le_rfl).antisymm (g le_rfl)
  refine ⟨b, r, h, fun w => h0_le (subquotient_bot_of_bdl b) fun X x _ le => ?_, fun w => h0_le (subquotient_top_of_bundle₂ b) fun X x le _ => ?_⟩ <;>
    obtain ⟨Z, z, r', h', l, g⟩ := H X x
  · simpa [r', h', rk_bot] using le_h0 (subquotient_bot_of_bdl a) z bot_le (l le) w
  · simpa only [r, h, r', h'] using le_h0 (subquotient_top_of_bundle₂ a) z (g le) le_top w

theorem of_emb (f : Emb L' L) (H : ∀ X : L'.Sub Unit, Bdl X → Bdl (f X) ∧ ht (f X) = ht X) (b : Bdl B) : HasFewerSections (f B) B :=
  of_forall b fun X x => ⟨f X, (H X x).1, (f.rk_eq X).symm, (H X x).2.symm, f.le_iff.2, f.le_iff.2⟩

theorem of_keeps {φ : Ext L L'} (k : φ.KeepsSlopes) (a : Bdl A) : HasFewerSections A (φ A) := by
  have le {Y' Y : L.Sub Unit} (s : IsSubbundlePair Y' Y) w : h0 (φ Y') (φ Y) w ≤ h0 Y' Y w := by
    obtain ⟨y', y, l⟩ := id s
    refine h0_le ⟨φ.bdl_iff.2 y', φ.bdl_iff.2 y, φ.le_iff.2 l⟩ fun X x p q => ?_
    have := k (D := 0) (w := w) (m := h0 Y' Y w - ht Y' + w * rk Y') y' y l (fun X x p q => by have := le_h0 s x p q w; simp; linarith) X x p q
    simp [← Pi.zero_def, φ.ht_eq y'] at this ⊢
    linarith
  exact ⟨φ.bdl_iff.2 a, φ.rk_eq A, φ.ht_eq a, by simpa using le (subquotient_bot_of_bdl a), by simpa using le (subquotient_top_of_bundle₂ a)⟩

theorem perm (g) (a : Bdl A) : HasFewerSections A (perm g A) := by
  simpa using of_emb (B := GaussianFoundations.perm g A) (GaussianFoundations.perm g⁻¹) (fun _ b => ⟨by simpa, Invariant.ht_perm _ b⟩) (by simpa)

theorem turn {T} (p : IsPacking T) (n : Neutral T) (a : Bdl A) : HasFewerSections A (turn T A) := of_forall ((bundle_neutralAut_iff p n).2 a) fun X x => by
  obtain ⟨Y, rfl⟩ : ∃ Y, Galois.turn T Y = X := ⟨_, turn_unit.trans (p.packs.pack_unpack X)⟩
  rw [bundle_neutralAut_iff p n] at x
  exact ⟨Y, x, rk_turn p Y, ht_turn p n x, by simp only [← Maass.turnEmb_apply p, Emb.le_iff, imp_self, and_self]⟩

@[simps] def pad (s : HasFewerSections P.A B) : Pad L' := ⟨B, P.κ, s.rk_eq ▸ P.rk_lt, P.κ_pos⟩

theorem pad_r (s : HasFewerSections P.A B) : s.pad.r = P.r := congrArg (1 - ·) s.rk_eq

theorem steady (s : HasFewerSections P.A B) (p : Steady x ε P) : Steady x ε s.pad := by
  refine ⟨s.bdl, by rw [pad_r, pad_A, s.ht_eq]; exact p.ht_le, (slopesGe_iff (subquotient_top_of_bundle₂ s.bdl)).2 (le_trans ?_ ((slopesGe_iff p.subquotient_top).1 p.ge)),
    s.pad_r ▸ le_trans ?_ p.h1_le, p.small⟩
  · have a := h0_sub_h1 P.A ⊤ (-(x - ε)); have b := h0_sub_h1 B ⊤ (-(x - ε))
    simp only [s.ht_eq, s.rk_eq, Degrees.ht_top, rk_top] at a b
    linarith [s.quot (-(x - ε))]
  · have a := h0_sub_h1 ⊥ P.A P.κ⁻¹; have b := h0_sub_h1 ⊥ B P.κ⁻¹
    simp [s.ht_eq, s.rk_eq, rk_bot] at a b ⊢
    linarith [s.sub P.κ⁻¹]

end HasFewerSections

theorem Steady.mono (s : Steady x ε P) (l : |x - y| + ε ≤ δ) : Steady y δ P := by
  have r := P.r_pos.le; have := le_abs_self (x - y); have := neg_abs_le (x - y)
  exact ⟨s.bdl, s.ht_le.trans (mul_le_mul_of_nonneg_right (by linarith) r), (slopesGe_iff s.subquotient_top).2 (s.ge.h1_eq s.subquotient_top (by linarith)).le,
    s.h1_le.trans (mul_le_mul_of_nonneg_right (by linarith) r), s.small.trans (by linarith)⟩

theorem eventually_even (x0 : 0 < x) (e : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ P : Pad L, Steady x ε P → IsEven ⊤ P.A x η η := by
  filter_upwards [small (ε := η / 2) id, small (ε := η * η / 2) id, small (ε := η) (· * (7 + 4 * x / η))] with ε a b c P s using s.isEven x0 e a b c

theorem frequently_hasFewerSections [Integers.Large L] {φ : Ext L L'} (k : φ.Keeps) (s : (Neutral : Class L').HasSwaps) :
    ∃ᶠ c : Copy L' L in φ.copies, ∀ B, c.dom B → Bdl B → HasFewerSections B (c B) := by
  refine frequently_iff.2 fun {t} m => ?_
  obtain ⟨S, sub, c, le⟩ := mem_countableGenerate_iff.1 m
  obtain ⟨f, hf⟩ := (c.insert .univ).exists_eq_range (Set.insert_nonempty ..)
  have ex n : ∃ (ι : Type) (_ : Finite ι) (X : L.Sub ι) (D : ι → L.Div) (Y : L'.Sub ι), ∀ c : Copy L' L,
      c.dom Y ∧ c (φ X) = X ∧ (∀ Z, c.dom Z → vol D (c Z) = vol (fun i => φ.div (D i)) Z) → c ∈ f n := by
    obtain e | m : f n ∈ insert .univ S := hf ▸ Set.mem_range_self n
    · exact ⟨Unit, inferInstance, ⊥, 0, ⊥, fun _ _ => e ▸ trivial⟩
    · obtain ⟨⟨ι, X, D, Y⟩, e⟩ := sub m
      exact ⟨ι, ‹_›, X, D, Y, fun _ h => e ▸ h⟩
  choose ι _ X D Y meets using ex
  obtain ⟨V, hV⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun p : Σ n, ι n => D p.1 p.2)
  choose e he using fun n i => hV ⟨⟨n, i⟩, rfl⟩
  obtain ⟨P, _, i, j, -, -, keeps, h⟩ := Integers.Large.copy φ k.slopes s X V Y
  choose y x U u v using h
  let τ := i.toFieldEmbedding.transfer j.toFieldEmbedding
  have eq {ι : Type} [Finite ι] (Z : P.Sub ι) : τ (i Z) = j Z := SitedFieldEmbedding.transfer_apply i.toFieldEmbedding j.toFieldEmbedding
  let c : Copy L' L := ⟨i.toFieldEmbedding.range.toClass, i.toFieldEmbedding.range.closed, fun g _ => SubField.perm_mem _ g, τ.toPartialRankEmbedding, fun g _ => τ.map_perm g, by
    rintro ι _ _ ⟨Z, -, rfl⟩ (b : Bdl (i Z))
    change Bdl (τ (i Z)) ∧ ht (τ (i Z)) ≤ ht (i Z)
    rw [i.bdl_iff] at b
    simp [eq, Ext.bdl_iff, Ext.ht_eq, b]⟩
  replace eq {ι : Type} [Finite ι] (Z : P.Sub ι) : c (i Z) = j Z := eq Z
  refine ⟨c, le fun w m => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : w ∈ Set.range f := hf ▸ Set.mem_insert_of_mem _ m
    obtain ⟨Z, a, b⟩ := x n
    refine meets n c ⟨(y n).imp fun _ h => ⟨trivial, h⟩, by rw [← a, eq, b], ?_⟩
    rintro _ ⟨Z, -, rfl⟩
    change vol _ (c (i Z)) = vol _ (i Z)
    have := j.vol_eq (fun a => U (e n a)) Z |>.trans (i.vol_eq ..).symm
    simpa only [u, v, he, eq] using this
  · rintro _ ⟨Z, -, rfl⟩ (b : Bdl (i Z))
    rw [i.bdl_iff] at b
    exact (HasFewerSections.of_emb i.toEmb (fun _ b => ⟨i.bdl_iff.2 b, i.ht_eq b⟩) b).trans (show HasFewerSections Z (c (i Z)) from eq Z ▸ .of_keeps keeps b)

end SteinbergRankThree.Constants
