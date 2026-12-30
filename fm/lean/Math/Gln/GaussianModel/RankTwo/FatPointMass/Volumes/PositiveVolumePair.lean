import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.WeightedSize
import Gln.GaussianModel.RankTwo.FatPointMass.Defs

noncomputable section
namespace RankTwoForms.Mass.Volumes
open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] {S : GenericSurface Ω} {T : Surf k}

theorem exists_change {z : SitedFieldEmbedding Ω k} (h : S.surf.IsChange T (z.comp S.const.incl)) : ∃ e : Change S.variety T.V, ∀ X, e.sys X = (S.moving z).sysMap X := by
  obtain ⟨e, h⟩ := h
  have this (X : Ω.Sub Unit) : e.comp S.toSurf X = S.moving z X := (e.comp_apply S.toSurf (X := X) trivial).trans (by rw [h]; rfl)
  exact ⟨e.comp S.toSurf, fun X => congrArg₂ sys (this _) (this _)⟩

variable (e : Change S.variety T.V)

theorem rational_prod {u : ℕ → ℕ} {s : ℕ → Multiset Member} {d : ℝ} (p : 0 ≤ d) (h : ∀ i, ∀ᶠ n in hyperfilter ℕ, Member.degree (s n) i ≤ d * u n) :
    (T.V.family.scale u).Rational (fun n => e.sys (S.prod (s n))) ∧ ∀ i, (T.V.family.scale u).deg (fun n => e.sys (S.prod (s n))) i ≤ d := by
  have ⟨r, b⟩ := S.rational_prod (𝓕 := S.variety.family.scale u) (fun _ => rfl) (a := fun _ => d) (s := s) fun i ε z =>
    (h i).mono fun n h => h.trans (mul_le_mul (by linarith) (by simp) (by simp) (by positivity))
  exact ⟨(e.family.scale u).rational r, fun i => (congrFun ((e.family.scale u).deg r.over) i).trans_le (b i)⟩

theorem fixed_member (m) : T.Fixed (e.sys (S.sys m)) ∧ ∀ i, (T.cls (e.sys (S.sys m))).1 i = m.scale i := by
  have ⟨r, b⟩ := S.rational_prod (𝓕 := S.variety.family) (fun _ => rfl) (a := m.scale) (s := fun _ => {m}) fun i ε z => by simp [z.le]
  simp only [Members.prod_singleton] at r b
  have x : T.Fixed (e.sys (S.sys m)) := e.family.rational r
  refine ⟨x, fun i => (x.cls_fst i).trans ((congrFun (e.family.deg r.over) i).trans ((b i).antisymm ?_))⟩
  have : ht ((S.height i).emb (⊤ ⊓ S.member m)) ≤ S.variety.family.deg (fun _ => S.sys m) i * _ := (Change.bdl_and_height_le_deg_mul_rankModulo r i).2
  rw [top_inf_eq, S.height_member, ← Sys.rank_sys, ← Members.sys, S.rank_sys] at this
  linarith

def pair : Multiset Member := {.of 2 1, .of 1 2}

theorem degree_pair (i) : Member.degree pair i = 3 := by fin_cases i <;> norm_num [pair]

theorem one_le_vol {σ : SitedFieldEmbedding Ω (Fun k)} (h : ∀ X, e.sys X = σ.sysMap X) :
    T.Fixed (σ.sysMap (S.prod pair)) ∧ 1 ≤ T.V.family.vol (T.V.family.cls fun _ => σ.sysMap (S.prod pair)) := by
  have vol (X) : T.V.family.vol (T.V.family.cls fun _ => X) = Surf.dot (T.cls X) (T.cls X) / 2 := by simp [Surf.dot_cls, Varieties.vol, sq]
  have f := fixed_member e
  have n (m) := (T.nef_cls (e.sys (S.sys m))).norm_snd_sq_le
  rw [show σ.sysMap (S.prod pair) = e.sys (S.sys (.of 2 1)) * e.sys (S.sys (.of 1 2)) by simp [pair, h], vol, Surf.cls_mul (f _).1 (f _).1, Surf.dot_self]
  refine ⟨(f _).1.mul (f _).1, ?_⟩
  have a := n (.of 2 1)
  have b := n (.of 1 2)
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, (f _).2, Member.of_zero, Member.of_one, two_pos, one_pos] at a b ⊢
  grw [norm_add_le, add_sq_le, a, b]; norm_num

end RankTwoForms.Mass.Volumes
