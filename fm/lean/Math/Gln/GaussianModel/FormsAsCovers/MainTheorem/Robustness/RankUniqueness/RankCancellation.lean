import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankUniqueness.GrothendieckClasses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankUniqueness.RealCombinations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.KoszulHomologyLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DeepSheafTests

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Unique
open CategoryTheory Limits ZeroObject RamanujanBound Filter Finset
open Ranks (IsRank IsFit Stage)
open GenericFibreTheory.Rational (Spaces)

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [Ring R] [BigLength R]

theorem len_short {T : ShortComplex (Spaces R)} (t : T.ShortExact) : len T.X₂ = len T.X₁ + len T.X₃ := by
  have := t.mono_f; have := t.epi_g; rw [len_of_exact t.exact, rank_of_mono, rank_of_epi]

def rowLen (a : G) : Cls (GrMod 𝒜 (Spaces R)) →+ ℝ := .comp (Cls.lift len (fun _ _ => len_congr) (len_of_isZero (isZero_zero _)) len_biprod) (Cls.map (GrMod.eval _ _ a))

def rowDefectHom (𝔸 : Axes 𝒜 r) (a : G) : Cls (GrMod 𝒜 (Spaces R)) →+ ℝ := Cls.lift (Ranks.koszulHomologyLength₃ 𝔸 · a) (fun _ _ => Ranks.koszulHomologyLength_eq_of_iso)
  (by simpa [Ranks.defect_biprod] using Ranks.koszulHomologyLength_eq_of_iso (𝔸 := 𝔸) (c := a) (isoZeroBiprod (Y := 0) (isZero_zero (GrMod 𝒜 (Spaces R))))) fun _ _ => Ranks.defect_biprod

def setting (𝔸 : Axes 𝒜 r) (N : ℕ) (F : GrMod 𝒜 (Spaces R)) : Setting (Cls (GrMod 𝒜 (Spaces R))) :=
  ⟨Unique.IsExt, .add, .refl, ∑ n ∈ Icc 1 N, rowLen (n • 𝔸.h), ∑ n ∈ Icc 1 N, rowDefectHom 𝔸 (n • 𝔸.h), cls F⟩

variable {𝔸 : Axes 𝒜 r} {N : ℕ} {F M : GrMod 𝒜 (Spaces R)} {a b c : Cls (GrMod 𝒜 (Spaces R))}

theorem size_cls : (setting 𝔸 N F).size (cls M) = ∑ n ∈ Icc 1 N, len (M.obj (n • 𝔸.h)) := AddMonoidHom.finsetSum_apply ..

theorem defect_cls_eq_sum : (setting 𝔸 N F).flaw (cls M) = ∑ n ∈ Icc 1 N, Ranks.koszulHomologyLength₃ 𝔸 M (n • 𝔸.h) := AddMonoidHom.finsetSum_apply ..

theorem size_nonneg : ∀ a, 0 ≤ (setting 𝔸 N F).size a := cls_surjective.forall.2 fun _ => size_cls.ge.trans' (sum_nonneg fun _ _ => len_nonneg _)

theorem IsExt.len : Unique.IsExt a b c → ∀ g, rowLen g b = rowLen g a + rowLen g c := by
  rintro ⟨_, s, rfl, rfl, rfl⟩ g; exact len_short (s.map_of_exact (GrMod.eval _ _ g))

theorem IsExt.size (e : Unique.IsExt a b c) : (setting 𝔸 N F).size b = (setting 𝔸 N F).size a + (setting 𝔸 N F).size c := by simp [setting, e.len, sum_add_distrib]

theorem IsExt.koszulHomologyLength_of_isExt : Unique.IsExt a b c → letI f := (setting 𝔸 N F).flaw; f c ≤ f b + f a ∧ f b ≤ f a + f c := by
  rintro ⟨_, s, rfl, rfl, rfl⟩; simp only [defect_cls_eq_sum, ← sum_add_distrib]
  exact ⟨sum_le_sum fun _ _ => (Ranks.koszulHomologyLength_shortExact_le s).2.1, sum_le_sum fun _ _ => (Ranks.koszulHomologyLength_shortExact_le s).1⟩

theorem size_le_of_fit {η x} : (setting 𝔸 N F).Fit η x a → (setting 𝔸 N F).size a ≤ x * (setting 𝔸 N F).size (cls F)
  | ⟨⟨_, l, q, e⟩, _⟩ => ((le_add_of_nonneg_right (size_nonneg q)).trans (IsExt.size e).ge).trans
    (by rw [map_nsmul, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right l (size_nonneg _))

end

variable {ι : Type} (𝒰 : Ultrafilter ι) {r : ℕ} {L : ι → Stage r} (𝔸 : ∀ i, Axes (L i).𝒜 r) (N : ℕ) (F : ∀ i, (L i).Mod)

structure Cancel (Λ : ℝ) (σ τ : (∀ i, (L i).Mod) → ℝ) : Prop where
  left : IsRank 𝒰 N σ
  right : IsRank 𝒰 N τ
  le ⦃M : ∀ i, (L i).Mod⦄ ⦃x η : ℝ⦄ : 0 < x → 0 < η → (∀ᶠ i in 𝒰, letI S := setting (𝔸 i) N (F i); ∃ a z, S.Fit η x a ∧ S.Fit η x z ∧ Unique.IsExt a z (cls (M i))) →
    |σ M + τ M| ≤ Λ * (x * η)

def Short (a : ∀ i, Cls (L i).Mod) : Prop := ∃ m, ∀ᶠ i in 𝒰, (setting (𝔸 i) N (F i)).size (a i) ≤ m

def read (σ : (∀ i, (L i).Mod) → ℝ) (a : ∀ i, Cls (L i).Mod) : ℝ := σ fun i => (cls_surjective (a i)).choose

variable {𝒰 𝔸 N F} {σ τ : (∀ i, (L i).Mod) → ℝ} {a b c : ∀ i, Cls (L i).Mod} {M : ∀ i, (L i).Mod} {Λ δ η x : ℝ}

theorem Short.add : Short 𝒰 𝔸 N F a → Short 𝒰 𝔸 N F b → Short 𝒰 𝔸 N F (a + b)
  | ⟨_, p⟩, ⟨_, q⟩ => ⟨_, (p.and q).mono fun _ k => (map_add ..).trans_le (add_le_add k.1 k.2)⟩

theorem Short.parts (e : ∀ᶠ i in 𝒰, Unique.IsExt (a i) (b i) (c i)) : Short 𝒰 𝔸 N F b → Short 𝒰 𝔸 N F a ∧ Short 𝒰 𝔸 N F c
  | ⟨m, p⟩ => ⟨⟨m, (e.and p).mono fun _ k => le_of_add_le_of_nonneg_left (k.1.size.ge.trans k.2) (size_nonneg _)⟩,
    m, (e.and p).mono fun _ k => le_of_add_le_of_nonneg_right (k.1.size.ge.trans k.2) (size_nonneg _)⟩

variable (ray : ∀ i, (𝔸 i).h = (L i).h ∧ (L i).κ.unit = ∅)
include ray

theorem Short.isFit_of_short (s : Short 𝒰 𝔸 N F a) (e : ∀ᶠ i in 𝒰, cls (M i) = a i) : IsFit 𝒰 N M := s.imp fun _ k => (k.and e).mono fun i k n m =>
  ⟨le_trans (by rw [← k.2, size_cls, (ray i).1]; exact single_le_sum (f := fun n => len ((M i).obj (n • (L i).h))) (fun _ _ => len_nonneg _) m) k.1,
    by simp [Ranks.Kind.Inverts, (ray i).2]⟩

theorem read_eq (k : IsRank 𝒰 N σ) (s : Short 𝒰 𝔸 N F a) (e : ∀ᶠ i in 𝒰, cls (M i) = a i) : read σ a = σ M := by
  obtain ⟨f, iso⟩ := skolem.1 (e.mono fun i e => (cls_eq.1 ((cls_surjective (a i)).choose_spec.trans e.symm)).elim fun f => Exists.intro (p := IsIso) f.hom inferInstance)
  simpa [sub_eq_zero] using! k.near (η := 0) f (s.isFit_of_short ray (.of_forall fun i => (cls_surjective (a i)).choose_spec)) (s.isFit_of_short ray e)
    (iso.mono fun i _ => sum_nonpos fun n _ => (isoError_of_isIso ((GrMod.eval _ _ (n • (L i).h)).map (f i))).le)

theorem read_add (k : IsRank 𝒰 N σ) (s : Short 𝒰 𝔸 N F a) (t : Short 𝒰 𝔸 N F b) : read σ (a + b) = read σ a + read σ b :=
  have e (a : ∀ i, Cls (L i).Mod) (i) := (cls_surjective (a i)).choose_spec
  (read_eq ray k (s.add t) (.of_forall fun i => (cls_sum ..).trans (congrArg₂ (· + ·) (e a i) (e b i)))).trans (k.sum (s.isFit_of_short ray (.of_forall (e a))) (t.isFit_of_short ray (.of_forall (e b))))

theorem read_congr (k : IsRank 𝒰 N σ) (s : Short 𝒰 𝔸 N F b) (e : ∀ᶠ i in 𝒰, a i = b i) : Short 𝒰 𝔸 N F a ∧ read σ a = read σ b :=
  ⟨s.imp fun _ k => (k.and e).mono fun _ k => k.2 ▸ k.1, (read_eq ray k s (e.mono fun i => (cls_surjective (a i)).choose_spec.trans)).symm⟩

omit ray in
theorem exists_sequence (e : ∀ᶠ i in 𝒰, Unique.IsExt (a i) (b i) (c i)) :
    ∃ T : ∀ i, ShortComplex (L i).Mod, (∀ᶠ i in 𝒰, (T i).ShortExact) ∧ (∀ᶠ i in 𝒰, cls (T i).X₁ = a i) ∧ (∀ᶠ i in 𝒰, cls (T i).X₂ = b i) ∧ ∀ᶠ i in 𝒰, cls (T i).X₃ = c i :=
  have _ (i) : Nonempty (ShortComplex (L i).Mod) := let O : (L i).Mod := 0; ⟨.mk (𝟙 O) (0 : O ⟶ O) comp_zero⟩
  (skolem.1 e).imp fun _ k => by simpa only [eventually_and] using k

theorem read_ext (k : IsRank 𝒰 N σ) (s : Short 𝒰 𝔸 N F b) (e : ∀ᶠ i in 𝒰, Unique.IsExt (a i) (b i) (c i)) : read σ b ≤ read σ a + read σ c ∧
    ((∀ᶠ i in 𝒰, (setting (𝔸 i) N (F i)).size (a i) ≤ δ) → |read σ b - read σ c| ≤ N * δ) ∧
      ((∀ᶠ i in 𝒰, (setting (𝔸 i) N (F i)).size (c i) ≤ δ) → |read σ a - read σ b| ≤ N * δ) := by
  obtain ⟨⟨T, t, x, y, z⟩, u, v⟩ := And.intro (exists_sequence e) (s.parts e)
  rw [read_eq ray k u x, read_eq ray k s y, read_eq ray k v z]
  refine ⟨k.ext t (s.isFit_of_short ray y) (v.isFit_of_short ray z), fun l => k.near (T · |>.g) (s.isFit_of_short ray y) (v.isFit_of_short ray z) ?_, fun l => k.near (T · |>.f) (u.isFit_of_short ray x) (s.isFit_of_short ray y) ?_⟩
  all_goals
    filter_upwards [l, t, x, z] with i l t x z
    simp only [← x, ← z, size_cls, (ray i).1] at l
    refine (sum_le_sum fun n _ => ?_).trans l
    have t := t.map_of_exact (GrMod.eval _ _ (n • (L i).h))
    have _ : Mono ((T i).f.app (n • (L i).h)) := t.mono_f; have _ : Epi ((T i).g.app (n • (L i).h)) := t.epi_g
    have : len ((T i).X₂.obj _) = len ((T i).X₁.obj _) + len ((T i).X₃.obj _) := len_short t
    rw [isoError_eq]; linarith only [this, rank_of_mono ((T i).f.app (n • (L i).h)), rank_of_epi ((T i).g.app (n • (L i).h))]

theorem Cancel.pair (k : Cancel 𝒰 𝔸 N F Λ σ τ) (bed : Short 𝒰 𝔸 N F (cls <| F ·)) (x0 : 0 < x) (δ0 : 0 < δ) {z q a' z' q' s t : ∀ i, Cls (L i).Mod}
    (h : ∀ᶠ i in 𝒰, letI S := setting (𝔸 i) N (F i); (S.Ext (a i) (z i) (q i) ∧ S.Ext (a' i) (z' i) (q' i) ∧ S.Near (x * δ) (q i) (q' i)) ∧
      (S.Fit δ x (a i) ∧ S.Fit δ x (z i) ∧ S.Fit δ x (a' i) ∧ S.Fit δ x (z' i)) ∧ S.size (s i) ≤ x * δ ∧ S.Fit η x (t i) ∧ b i = z i + a' i + s i + t i ∧ c i = a i + z' i) :
    Short 𝒰 𝔸 N F b ∧ Short 𝒰 𝔸 N F c ∧ |read σ b - read σ c - read σ t| ≤ 3 * (Λ + N) * (x * δ) := by
  simp only [eventually_and] at h
  obtain ⟨⟨e, e', near⟩, ⟨fa, fz, fa', fz'⟩, small, ft, eb, ec⟩ := h
  have short {η} {a : ∀ i, Cls (L i).Mod} (f : ∀ᶠ i in 𝒰, (setting (𝔸 i) N (F i)).Fit η x (a i)) : Short 𝒰 𝔸 N F a :=
    let ⟨m, l⟩ := bed; ⟨x * m, (f.and l).mono fun _ k => (size_le_of_fit k.1).trans (mul_le_mul_of_nonneg_left k.2 x0.le)⟩
  have zero : ∀ᶠ i in 𝒰, (setting (𝔸 i) N (F i)).Fit δ x ((0 : ∀ i, Cls (L i).Mod) i) := .of_forall fun _ => .zero x0.le δ0.le
  have cancel {a z q : ∀ i, Cls (L i).Mod} (f : ∀ᶠ i in 𝒰, (setting (𝔸 i) N (F i)).Fit δ x (a i)) (g : ∀ᶠ i in 𝒰, (setting (𝔸 i) N (F i)).Fit δ x (z i))
      (e : ∀ᶠ i in 𝒰, Unique.IsExt (a i) (z i) (q i)) : |read σ q + read τ q| ≤ Λ * (x * δ) :=
    k.le x0 δ0 ((f.and (g.and e)).mono fun i h => ⟨_, _, h.1, h.2.1, (cls_surjective (q i)).choose_spec.symm ▸ h.2.2⟩)
  have own {z} (f) := abs_le.1 (cancel (z := z) zero f (.of_forall fun _ => .refl _))
  simp only [Setting.Near, skolem, eventually_and] at near
  obtain ⟨u, v, w, p₁, p₂, l⟩ := near
  have n₁ := abs_le.1 ((read_ext ray k.1 ((short fz).parts e).2 p₁).2.1 (l.mono fun _ l => le_of_add_le_of_nonneg_left l (size_nonneg _)))
  have n₂ := abs_le.1 ((read_ext ray k.1 ((short fz').parts e').2 p₂).2.2 (l.mono fun _ l => le_of_add_le_of_nonneg_right l (size_nonneg _)))
  have n₃ := abs_le.1 ((read_ext (a := 0) ray k.1 ⟨_, small⟩ (.of_forall fun _ => .refl _)).2.2 small)
  have n₄ := read_add ray k.1 (short zero) (short zero)
  rw [add_zero] at n₄
  have s₁ := (short fz).add (short fa')
  obtain ⟨⟨sb, rb⟩, sc, rc⟩ := And.intro (read_congr ray k.1 ((s₁.add ⟨_, small⟩).add (short ft)) eb) (read_congr ray k.1 ((short fa).add (short fz')) ec)
  refine ⟨sb, sc, ?_⟩
  rw [rb, rc, read_add ray k.1 (s₁.add ⟨_, small⟩) (short ft), read_add ray k.1 s₁ ⟨_, small⟩, read_add ray k.1 (short fz) (short fa'), read_add ray k.1 (short fa) (short fz'), abs_le]
  have sub {σ} (k : IsRank 𝒰 N σ) := And.intro (read_ext (δ := 0) ray k (short fz) e).1 (read_ext (δ := 0) ray k (short fz') e').1
  constructor <;> linarith only [n₁, n₂, n₃, n₄, sub k.1, sub k.2, own fa, own fz, own fa', own fz', abs_le.1 (cancel fa fz e), abs_le.1 (cancel fa' fz' e')]

theorem Cancel.agree {σ' τ'} (k : Cancel 𝒰 𝔸 N F Λ σ τ) (k' : Cancel 𝒰 𝔸 N F Λ σ' τ') (bed : Short 𝒰 𝔸 N F (cls <| F ·)) (x0 : 0 < x) (δ0 : 0 < δ) {ε}
    (tiny : ∀ M : ∀ i, (L i).Mod, (∀ᶠ i in 𝒰, (setting (𝔸 i) N (F i)).Fit η x (cls (M i))) → |σ M - σ' M| ≤ ε)
    (h : ∀ᶠ i in 𝒰, letI S := setting (𝔸 i) N (F i); ∃ α β α' β', S.Pair δ η x α β ∧ S.Pair δ η x α' β' ∧ cls (M i) + (β + α') = α + β') :
    |σ M - σ' M| ≤ 12 * (Λ + N) * (x * δ) + 2 * ε := by
  have key {α β : ∀ i, Cls (L i).Mod} (p : ∀ᶠ i in 𝒰, (setting (𝔸 i) N (F i)).Pair δ η x (α i) (β i)) :
      Short 𝒰 𝔸 N F α ∧ Short 𝒰 𝔸 N F β ∧ |read σ α - read σ β - (read σ' α - read σ' β)| ≤ 6 * (Λ + N) * (x * δ) + ε := by
    simp only [Setting.Pair, skolem] at p
    obtain ⟨_, _, _, _, _, _, _, t, p⟩ := p
    have u := k.pair ray bed x0 δ0 p
    have w : |read σ t - read σ' t| ≤ ε := tiny _ (p.mono fun i h => (cls_surjective (t i)).choose_spec.symm ▸ h.2.2.2.1)
    refine ⟨u.1, u.2.1, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith only [abs_le.1 u.2.2, abs_le.1 (k'.pair ray bed x0 δ0 p).2.2, abs_le.1 w]
  simp only [skolem, eventually_and] at h
  obtain ⟨α, β, α', β', p, q, e⟩ := h
  obtain ⟨⟨a, b, u⟩, a', b', v⟩ := And.intro (key p) (key q)
  have s : Short 𝒰 𝔸 N F (cls <| M ·) := (a.add b').imp fun _ l => (l.and e).mono fun i l =>
    le_of_add_le_of_nonneg_left ((map_add ..).ge.trans (le_of_eq_of_le (congrArg _ l.2) l.1)) (size_nonneg _)
  have sum {σ} (k : IsRank 𝒰 N σ) : σ M + (read σ β + read σ α') = read σ α + read σ β' := by
    rw [← read_eq ray k s (.of_forall fun _ => rfl), ← read_add ray k b a', ← read_add ray k a b', ← read_add ray k s (b.add a')]; exact (read_congr ray k (a.add b') e).2
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [abs_le.1 u, abs_le.1 v, sum k.1, sum k'.1]

end FormsAsCovers.Summit.Robustness.Unique
