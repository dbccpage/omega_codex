import Gln.GaussianModel.Ramanujan.LengthCategory.Operators
import Gln.GaussianModel.Ramanujan.LengthCategory.ColourMeasures
import Gln.GaussianModel.Ramanujan.LengthCategory.NullQuotient
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits
variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]

theorem shortExact_kernel_image {X Y : C} (f : X ⟶ Y) :
    (ShortComplex.mk (kernel.ι f) (factorThruImage f) (by simp [← cancel_mono (image.ι f)])).ShortExact :=
  by refine ShortComplex.shortExact_of_iso ?_ (shortExact_kernel (factorThruImage f)); exact ShortComplex.isoMk (kernelFactorThruImage f) (.refl _) (.refl _)

theorem shortExact_image_cokernel {X Y : C} (f : X ⟶ Y) :
    (ShortComplex.mk (image.ι f) (cokernel.π f) (by simp [← cancel_epi (factorThruImage f)])).ShortExact :=
  by refine ShortComplex.shortExact_of_iso ?_ (shortExact_cokernel (image.ι f)); exact ShortComplex.isoMk (.refl _) (.refl _) (cokernelImageι f)

namespace Ops
variable [SemiLength C] [SemiLength D] {𝔄 𝔅 : Type*}

theorem rank_add_le_of_shortExact {S : ShortComplex (Ops 𝔅 C)} (s : S.ShortExact) (B : 𝔅) : rank (S.X₁.e B) + rank (S.X₃.e B) ≤ rank (S.X₂.e B) := by
  have := s.mono_f; have := s.epi_g
  have z : S.f.f ≫ S.g.f = 0 := congr($(S.zero).f)
  have h := rank_frobenius S.f.f (S.X₂.e B) S.g.f
  rw [← S.f.comm, S.g.comm, reassoc_of% z] at h
  simpa using h

variable [BooleanAlgebra 𝔄] [BooleanAlgebra 𝔅] {U V W : Ops 𝔅 C} {v w : 𝔅 → ℝ} {A B : 𝔅}

def ObeysSetRulesModuloNull (U : Ops 𝔅 C) : Prop := SetRules fun B => (NullSerreQuotient.Q C).map (U.e B)

theorem honest_of_setRules (h : SetRules U.e) : U.ObeysSetRulesModuloNull := h.map _

theorem honest_iff_rank_eq_zero : U.ObeysSetRulesModuloNull ↔ rank (U.e ⊤ - 𝟙 _) = 0 ∧ (∀ A B, rank (U.e (A ⊓ B) - U.e A ≫ U.e B) = 0) ∧
    ∀ A B, Disjoint A B → rank (U.e (A ⊔ B) - (U.e A + U.e B)) = 0 := by
  simp only [← NullSerreQuotient.map_eq_iff, Functor.map_add, Functor.map_comp, CategoryTheory.Functor.map_id]
  exact ⟨fun h => ⟨h.1, h.2, fun _ _ => SetRules.sup h⟩, fun h => ⟨h.1, h.2.1, h.2.2 _ _⟩⟩

theorem ObeysSetRulesModuloNull.of_mono (h : V.ObeysSetRulesModuloNull) (f : U ⟶ V) [Mono f] : U.ObeysSetRulesModuloNull :=
  SetRules.of_mono h ((NullSerreQuotient.Q C).map f.f) fun B => by simp only [← Functor.map_comp, Hom.comm]

theorem ObeysSetRulesModuloNull.of_epi (h : U.ObeysSetRulesModuloNull) (f : U ⟶ V) [Epi f] : V.ObeysSetRulesModuloNull :=
  SetRules.of_epi h ((NullSerreQuotient.Q C).map f.f) fun B => by simp only [← Functor.map_comp, Hom.comm]

theorem ObeysSetRulesModuloNull.rank_add {S : ShortComplex (Ops 𝔅 C)} (h : S.X₂.ObeysSetRulesModuloNull) (s : S.ShortExact) (B : 𝔅) :
    rank (S.X₂.e B) = rank (S.X₁.e B) + rank (S.X₃.e B) := by
  have := s.mono_f; have := s.epi_g
  have c {U : Ops 𝔅 C} (h : U.ObeysSetRulesModuloNull) : rank (U.e Bᶜ) = len U - rank (U.e B) := by simpa [len_eq] using SetRules.rank_compl h B
  linarith [rank_add_le_of_shortExact s B, rank_add_le_of_shortExact s Bᶜ, c h, c (h.of_mono S.f), c (h.of_epi S.g), len_add S s]

inductive Attains : Ops 𝔅 C → (𝔅 → ℝ) → Prop
  | zero (U : Ops 𝔅 C) : Attains U 0
  | honest {U : Ops 𝔅 C} : ObeysSetRulesModuloNull U → Attains U fun B => rank (U.e B)
  | ext {S : ShortComplex (Ops 𝔅 C)} {v w : 𝔅 → ℝ} : S.ShortExact → Attains S.X₁ v → Attains S.X₃ w → Attains S.X₂ (v + w)

namespace Attains

theorem of_mono (h : Attains U v) (f : U ⟶ V) [Mono f] : Attains V v := by simpa using ext (shortExact_cokernel f) h (zero _)
theorem of_epi (h : Attains V v) (f : U ⟶ V) [Epi f] : Attains U v := by simpa using ext (shortExact_kernel f) (zero _) h

theorem bounds (h : Attains U v) (B : 𝔅) : 0 ≤ v B ∧ v B ≤ len U := by
  induction h with
  | zero => simp
  | @honest U => exact ⟨rank_nonneg _, rank_le_src (U.e B)⟩
  | ext s _ _ a b => exact ⟨add_nonneg a.1 b.1, (add_le_add a.2 b.2).trans (len_add _ s).ge⟩

theorem sup (h : Attains U v) (d : Disjoint A B) : v (A ⊔ B) = v A + v B := by
  induction h with
  | zero => simp
  | honest h => simpa using SetRules.rank_sup h d
  | ext s _ _ a b => simp only [Pi.add_apply, a, b]; ring

theorem split (h : Attains V v) {i : U ⟶ V} {p : V ⟶ W} {z} (t : (ShortComplex.mk i p z).ShortExact) :
    ∃ a b, Attains U a ∧ Attains W b ∧ v = a + b := by
  induction h generalizing U W with
  | zero => exact ⟨0, 0, zero _, zero _, by simp⟩
  | honest h =>
    have : Mono i := t.mono_f; have : Epi p := t.epi_g
    exact ⟨_, _, honest (h.of_mono i), honest (h.of_epi p), funext (ObeysSetRulesModuloNull.rank_add (S := .mk i p z) h t)⟩
  | @ext S v w s _ _ ih₁ ih₃ =>
    have : Mono i := t.mono_f; have : Epi p := t.epi_g; have := s.mono_f; have := s.epi_g
    obtain ⟨a, b, ha, hb, rfl⟩ := ih₁ (shortExact_kernel_image (S.f ≫ p))
    obtain ⟨c, d, hc, hd, rfl⟩ := ih₃ (shortExact_image_cokernel (i ≫ S.g))
    obtain ⟨m, hm⟩ : ∃ m, m ≫ i = kernel.ι (S.f ≫ p) ≫ S.f := t.exact.lift' _ (by simp)
    obtain ⟨e, he⟩ : ∃ e, p ≫ e = S.g ≫ cokernel.π (i ≫ S.g) := t.exact.desc' _ ((Category.assoc ..).symm.trans (cokernel.condition _))
    have := mono_of_mono_fac hm; have := epi_of_epi_fac he
    exact ⟨a + c, b + d, ext (shortExact_kernel_image (i ≫ S.g)) (ha.of_mono (kernel.lift (i ≫ S.g) m (by simp [reassoc_of% hm]))) hc,
      ext (shortExact_image_cokernel (S.f ≫ p)) hb (hd.of_epi (cokernel.desc (S.f ≫ p) e (by simp [he]))), by abel⟩

theorem le_rank (h : Attains U v) (B : 𝔅) : v B ≤ rank (U.e B) := by
  induction h with
  | zero => simp
  | honest => rfl
  | ext s _ _ a b => exact (add_le_add a b).trans (rank_add_le_of_shortExact s B)

theorem directed (h : Attains U v) (k : Attains U w) : ∃ u, Attains U u ∧ v ≤ u ∧ w ≤ u := by
  induction h generalizing w with
  | zero => exact ⟨w, k, fun B => (k.bounds B).1, le_rfl⟩
  | honest h => exact ⟨_, honest h, le_rfl, k.le_rank⟩
  | ext s _ _ ih₁ ih₃ =>
    obtain ⟨a, b, ha, hb, rfl⟩ := k.split s
    obtain ⟨c, hc, c₁, c₂⟩ := ih₁ ha
    obtain ⟨d, hd, d₁, d₂⟩ := ih₃ hb
    exact ⟨_, ext s hc hd, fun B => add_le_add (c₁ B) (d₁ B), fun B => add_le_add (c₂ B) (d₂ B)⟩

instance : Nonempty {v // Attains U v} := ⟨0, zero U⟩

end Attains

def supAttainedRank (U : Ops 𝔅 C) (B : 𝔅) : ℝ := ⨆ v : {v // Attains U v}, v.1 B

theorem Attains.le (h : Attains U v) (B : 𝔅) : v B ≤ U.supAttainedRank B :=
  le_ciSup (f := fun v : {v // Attains U v} => v.1 B) ⟨len U, Set.forall_mem_range.2 fun v => (v.2.bounds B).2⟩ ⟨v, h⟩

theorem supAttainedRank_le {c : ℝ} (h : ∀ v, Attains U v → v B ≤ c) : U.supAttainedRank B ≤ c := ciSup_le fun v => h _ v.2
@[simp] theorem supAttainedRank_nonneg (U : Ops 𝔅 C) (B : 𝔅) : 0 ≤ U.supAttainedRank B := (Attains.zero U).le B
theorem supAttainedRank_le_rank (U : Ops 𝔅 C) (B : 𝔅) : U.supAttainedRank B ≤ rank (U.e B) := supAttainedRank_le fun _ h => h.le_rank B
theorem supAttainedRank_le_len (U : Ops 𝔅 C) (B : 𝔅) : U.supAttainedRank B ≤ len U.obj := (U.supAttainedRank_le_rank B).trans (rank_le_src _)
theorem ObeysSetRulesModuloNull.supAttainedRank_eq (h : U.ObeysSetRulesModuloNull) (B : 𝔅) : U.supAttainedRank B = rank (U.e B) := (supAttainedRank_le_rank U B).antisymm ((Attains.honest h).le B)

theorem supAttainedRank_sup (U : Ops 𝔅 C) (d : Disjoint A B) : U.supAttainedRank (A ⊔ B) = U.supAttainedRank A + U.supAttainedRank B := by
  refine le_antisymm (supAttainedRank_le fun v h => h.sup d ▸ add_le_add (h.le A) (h.le B)) (ciSup_add_ciSup_le fun v w => ?_)
  obtain ⟨u, h, a, b⟩ := v.2.directed w.2
  linarith [a A, b B, h.sup d, h.le (A ⊔ B)]

theorem supAttainedRank_mono (U : Ops 𝔅 C) (l : A ≤ B) : U.supAttainedRank A ≤ U.supAttainedRank B := by
  rw [← sup_sdiff_cancel_right l, supAttainedRank_sup _ disjoint_sdiff_self_right]; simp

theorem isAdditive_supAttainedRank (B : 𝔅) : IsAdditive fun U : Ops 𝔅 C => U.supAttainedRank B := fun S s => by
  refine le_antisymm (supAttainedRank_le fun v h => ?_) (ciSup_add_ciSup_le fun v w => (Attains.ext s v.2 w.2).le B)
  obtain ⟨a, b, ha, hb, rfl⟩ := h.split s
  exact add_le_add (ha.le B) (hb.le B)

@[reducible] def map {𝔄 𝔅 : Type*} (F : C ⥤ D) (σ : 𝔄 → 𝔅) : Ops 𝔅 C ⥤ Ops 𝔄 D where
  obj U := ⟨F.obj U.obj, fun B => F.map (U.e (σ B))⟩
  map f := ⟨F.map f.f, fun B => by simp only [← F.map_comp, Hom.comm]⟩

instance {𝔄 𝔅 : Type*} (F : C ⥤ D) [F.Additive] (σ : 𝔄 → 𝔅) : (map F σ).Additive := ⟨hom_ext F.map_add⟩

theorem supAttainedRank_map (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {c : ℝ} [Scales F c] (hc : 0 ≤ c)
    {H : Type*} [FunLike H 𝔄 𝔅] [BoundedLatticeHomClass H 𝔄 𝔅] (σ : H) (U : Ops 𝔅 C) (B : 𝔄) :
    c * U.supAttainedRank (σ B) ≤ ((map F σ).obj U).supAttainedRank B := by
  have key {v} (h : Attains U v) : Attains ((map F σ).obj U) fun B => c * v (σ B) := by
    induction h with
    | zero => convert Attains.zero _; simp
    | @honest U h =>
      have : ((map F σ).obj U).ObeysSetRulesModuloNull := by
        have h := (honest_iff_rank_eq_zero (U := ⟨U.obj, fun B => U.e (σ B)⟩)).1 (SetRules.comp h σ)
        simp only at h
        simp +contextual only [honest_iff_rank_eq_zero, ← F.map_id, ← F.map_comp, ← F.map_add, ← F.map_sub, rank_map F, h, mul_zero, implies_true, and_self]
      simpa only [rank_map F] using Attains.honest this
    | @ext S _ _ s _ _ a b =>
      simp only [Pi.add_apply, mul_add]
      exact .ext (S := S.map (map F σ)) ((shortExact_iff _).2 (((shortExact_iff _).1 s).map_of_exact F)) a b
  rw [supAttainedRank, Real.mul_iSup_of_nonneg hc]
  exact ciSup_le fun v => (key v.2).le B

theorem supAttainedRank_congr {V : Ops 𝔄 C} (σ : 𝔅 ≃o 𝔄) (i : U.obj ≅ V.obj) (h : ∀ B, U.e B ≫ i.hom = i.hom ≫ V.e (σ B)) (B : 𝔅) :
    V.supAttainedRank (σ B) = U.supAttainedRank B := by
  have a := (supAttainedRank_map (𝟭 C) zero_le_one σ V B).trans ((isAdditive_supAttainedRank B).congr (isoMk (V := (map (𝟭 C) σ).obj V) i h)).ge
  have b := (supAttainedRank_map (𝟭 C) zero_le_one σ.symm U (σ B)).trans
    ((isAdditive_supAttainedRank (σ B)).congr (isoMk (U := (map (𝟭 C) σ.symm).obj U) (V := V) i (by simp [h]))).le
  rw [σ.symm_apply_apply] at b; linarith

end Ops
end RamanujanBound
