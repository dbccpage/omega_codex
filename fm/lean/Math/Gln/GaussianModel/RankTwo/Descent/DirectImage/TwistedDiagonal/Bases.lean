import Gln.GaussianModel.RankTwo.Descent.DirectImage.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.Basic
import Gln.GaussianModel.MaassForms.Variety.Degree.Block
import Gln.GaussianModel.MaassForms.Variety.Degree.Boxes
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Descent.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Image
variable {Ω : Lin} [Tensor Ω] {S : GenericSurface Ω} {T₀ T₁ T' R : Set Site} {t t' : Finset (Sys Ω)} {a a' ε ε' c θ z : ℝ} {g K K' : Ω.Sub Unit} {X : Sys Ω}

theorem exists_room (c : R.Countable) : ∃ T' : Set Site, T'.Countable ∧ Disjoint R T' ∧
    ∀ T : Set Site, T.Countable → Disjoint R T → ∃ g : Equiv.Perm Site, (∀ s ∈ R, g s = s) ∧ g '' T ⊆ T' := by
  let e := Infinite.natEmbedding Site
  obtain ⟨h, d⟩ := Site.exists_disjoint (Set.countable_range e) c
  refine ⟨_, (Set.countable_range e).image h, d, fun T t o => ?_⟩
  obtain ⟨i, inj⟩ := Set.countable_iff_exists_injOn.1 t
  obtain ⟨g, p⟩ := Site.exists_extend t ((h.injective.comp e.injective).comp_injOn inj)
  have l : g '' T ⊆ h '' Set.range e := Set.image_subset_iff.2 fun s m => ⟨_, ⟨i s, rfl⟩, (p s m).symm⟩
  obtain ⟨u, x, y⟩ := Site.exists_glue₂ c t 1 g o (by simpa using d.mono_right l)
  exact ⟨u, x, (Set.image_congr y).trans_subset l⟩

theorem exists_copy {O : Base S T₀ t a ε} {O' : Base S T₁ t' a' ε} {𝒜} (h : O.Extends 𝒜 c θ K O' K') (o : ∀ B ∈ 𝒜, On T₀ B) (k : On O.T K) {g : Equiv.Perm Site}
    (x : ∀ s ∈ T₀ ∪ O.T, g s = s) (l : g '' O'.T ⊆ T') (r : T'.Countable) :
    ∃ (P : Base S ∅ t' a' ε) (B : _), P.T = T' ∧ O.Extends 𝒜 c θ K P B ∧ sys (O.N ⊓ P.N) B = sys (O.N ⊓ O'.N) K' := by
  have fix {X : Ω.Sub Unit} (o : On (T₀ ∪ O.T) X) : perm g X = X := (On.congr (h := 1) o x).trans (perm_one _)
  have e (X Y : Ω.Sub Unit) := ((perm g).excess_hom_eq X Y).symm
  have n := fix (On.inr O.on_N)
  have s : sys (O.N ⊓ perm g O'.N) (perm g K') = sys (O.N ⊓ O'.N) K' := by rw [← sys_perm g _ K', Hom.map_inf, n]
  have j := congrArg Sys.rank s
  simp only [Sys.rank_sys] at j
  refine ⟨{ T := T', countable := r, off := by simp, N := perm g O'.N, A := perm g O'.A, on_N := On.mono (On.image O'.on_N g) l,
            on_A := On.mono (On.image O'.on_A g) l, κ := O'.κ, pos := O'.pos, box := by simpa only [sys_perm] using O'.box,
            tilt := by simpa only [sys_perm] using O'.tilt, hull := by simpa only [sys_perm] using O'.hull }, perm g K', rfl, ?_, s⟩
  constructor <;> try dsimp only
  · exact on_perm.2 (On.mono h.on fun s m => m.imp (fun m => (x s (.inr m)).symm ▸ m) fun m => l ⟨s, m, rfl⟩)
  · exact fix (On.inr k) ▸ (perm g).mono h.le
  · rw [j, ← e]; exact h.rank
  · intro B b C c l
    obtain ⟨C, rfl⟩ : ∃ D, perm g D = C := ⟨perm g⁻¹ C, by simp⟩
    have := h.share_le B b C (by simpa using c) ((perm g).le_iff.1 (by rwa [Hom.map_inf, n]))
    rw [e C, e C] at this
    simpa only [j, Hom.map_sup, fix (On.inl (o B b)), fix (On.inr O.on_A), Emb.excess_hom_eq] using this
  · intro C c l o
    have := h.le_share C c l o
    rw [e (C ⊓ _), Hom.map_inf, fix (On.inr o)] at this
    rwa [j]

theorem tilt_box (h : IsBox S a ε X) (a0 : 0 ≤ a) (e0 : 0 ≤ ε) (e : ε ≤ a) (l : a ≤ 1) (o : 1 ≤ z) (i) : (S.height i).tilt X z ≤ 12 * a * z := by
  obtain ⟨B, b, rfl⟩ := h
  have p (j) : (S.height i).tilt (B j) z ≤ 4 * a * z := by
    obtain rfl | n := eq_or_ne i j
    · exact ((b.same i).tilt_le (b.over i) (by linarith)).trans (by rw [abs_of_nonneg a0]; nlinarith)
    · exact ((b.other n).tilt_le (b.over j) (by linarith)).trans (by rw [abs_zero]; nlinarith)
  rw [Fin.prod_univ_two]
  linarith [(S.height i).tilt_mul_le_two (b.over 0) (b.over 1) (zero_le_one.trans o), p 0, p 1]

theorem box_mul_const (h : IsBox S a ε X) (e : 0 < ε) (c : S.const g) (p : g ≠ ⊥) : IsBox S a ε (X * sys g ⊥) := by
  obtain ⟨B, b, rfl⟩ := h
  have o : (sys g ⊥).Over S.const ⊤ := Sys.over_const c p
  have even {i D} (h : (S.height i).Even (B 0) D ε ε) : (S.height i).Even (B 0 * sys g ⊥) D ε ε := (Height.even_iff_block ((b.over 0).mul o)).2 <| by
    simpa using (h.block (b.over 0)).mul (Height.block_of_tilt (η := 0) o e ((S.height i).tilt_const c (Class.bot _) e.le).le (by simp))
  exact ⟨![B 0 * sys g ⊥, B 1], ⟨Fin.forall_fin_two.2 ⟨(b.over 0).mul o, b.over 1⟩, Fin.forall_fin_two.2 ⟨even (b.same 0), b.same 1⟩,
    fun {i} => by fin_cases i; exacts [fun n => even (b.other n), b.other]⟩, by simp [mul_right_comm]⟩

variable [Complete Ω]

@[reducible] def times (O : Base S T₀ t a ε) (e : 0 < ε) (r : R.Countable) (d : Disjoint (T₀ ∪ O.T) R) (c : S.const g) (p : g ≠ ⊥) (o : On R g) : Base S T₀ t a ε :=
  haveI s : sys (O.N ⊓ g) O.A = sys O.N O.A * sys g ⊥ := by rw [sys_mul O.on_N O.on_A (by sites) (Class.bot _), sup_bot_eq]
  { T := O.T ∪ R, countable := O.countable.union r, off := by sites [O.off], N := O.N ⊓ g, A := O.A, on_N := by sites [O.on_N], on_A := On.inl O.on_A
    κ := O.κ, pos := O.pos, box := s ▸ box_mul_const O.box e c p
    tilt i Λ l := by rw [s, Height.tilt_mul_const _ S.rich O.over c p l]; exact O.tilt i Λ l
    hull X m x Λ l := by
      rw [s, mul_right_comm, Sys.hull_mul_const S.rich (O.over.mul x).source (Sys.over_const c p) (mul_nonneg l O.pos.le)]
      exact O.hull X m x Λ l }

def weaken (D : ThickenedDiagonal S T₀ t a a' ε) (s : t' ⊆ t) (e : ε ≤ ε') : ThickenedDiagonal S T₀ t' a a' ε' :=
  { D with
    box := D.box.imp fun _ h => ⟨h.1.mono e e, h.2⟩
    tilt i Λ l := (D.tilt i Λ l).trans (by gcongr)
    hull X m x Λ l := (D.hull X (s m) x Λ l).trans (by gcongr)
    later n := ⟨(D.later n).pos, (D.later n).box.imp fun _ h => ⟨h.1.mono e e, h.2⟩, fun i Λ l => ((D.later n).tilt i Λ l).trans (by gcongr),
      fun X m x Λ l => ((D.later n).hull X m x Λ l).trans (by gcongr)⟩
    unit n := Set.Icc_subset_Icc (by gcongr) (by gcongr) (D.unit n) }

end RankTwoForms.Descent.Twist
