import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.HeightDescent.InductiveStep
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.IndependentCopies

noncomputable section
namespace SteinbergRankThree.Descent.Steps.Chain
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid
variable {K F : RankTwoForms.Ground} {e : K.Hom F} {n i j m l : ℕ} (c : OrderedCopies e.emb n)

def fld (m : ℕ) : SubField c.A := c.field (min m n)

instance : IsRich (fld c m).lin := (c.rich _ (min_le_right ..)).isRich_lin

theorem fld_mono (h : m ≤ l) : fld c m ≤ fld c l := c.mono (min_le_min_right _ h)

theorem fld_le (m) : fld c m ≤ c.field m := c.mono (min_le_left ..)

variable [NeZero n]

def low (i : ℕ) : SitedFieldEmbedding K.k (fld c 0).lin :=
  ((c.high (i % n)).comp e.emb).codRestrict _ fun _ _ X => c.mono (Nat.zero_le _) (c.low_mem _ (Nat.mod_lt _ (NeZero.pos n)) X)

@[simp] theorem incl_low {ι : Type} [Finite ι] (X : K.k.Sub ι) : (fld c 0).incl (low c i X) = c.high (i % n) (e.emb X) := SitedFieldEmbedding.incl_codRestrict ..

abbrev first : Multi := ⟨(fld c 0).lin, fun i => K.S.map (low c i)⟩
abbrev toFirst (i) : K.Hom ((first c).ground i) := K.toMap _
abbrev stage (m : ℕ) : Multi := (first c).map (SubField.inclusion (fld_mono c m.zero_le))
abbrev toStage (m) : (first c).Hom (stage c m) := (first c).toMap _

def copy (h : i % n < m) : SitedFieldEmbedding F.k (fld c m).lin :=
  have p := Nat.mod_lt i (NeZero.pos n); (c.high (i % n)).codRestrict _ fun _ _ X => c.mono (le_min h p) (c.high_mem _ p X)

@[simp] theorem incl_copy {ι : Type} [Finite ι] (h : i % n < m) (X : F.k.Sub ι) : (fld c m).incl (copy c h X) = c.high (i % n) X := SitedFieldEmbedding.incl_codRestrict ..

theorem copy_comp (h : i % n < m) : (copy c h).comp e.emb = (SubField.inclusion (fld_mono c m.zero_le)).comp (low c i) :=
  SitedFieldEmbedding.ext fun _ _ _ => (fld c m).incl.eq_iff.1 (by simp)

abbrev high (h : i % n < m) : F.Hom ((stage c m).ground i) := ⟨copy c h, e.change.cancel ((toFirst c i).change.trans ((toStage c m).change i)) (copy_comp c h)⟩

abbrev last (i) : F.Hom ((stage c n).ground i) := high c (Nat.mod_lt i (NeZero.pos n))

theorem nonempty_stair (lt : j < n) : Nonempty (Stair e (toStage c n) (last c) j) := by
  obtain ⟨I, 𝒰, σ, diag, old⟩ := c.view j lt
  have mod {i m} (h : i < m) : i % n < m := (Nat.mod_le ..).trans_lt h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : SitedFieldEmbedding (fld c (j + 1)).lin (FieldUltrapower 𝒰 F.k), ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), ρ X = σ ((fld c (j + 1)).incl X) :=
    ⟨σ.after _ fun _ _ X => fld_le c _ ((fld c _).incl_mem X), fun _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : SitedFieldEmbedding (fld c j).lin (FieldUltrapower 𝒰 K.k), ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), e.emb.upow 𝒰 (τ X) = σ ((fld c j).incl X) := by
    have r ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι) : (e.emb.upow 𝒰).range (σ ((fld c j).incl X)) := (SitedFieldEmbedding.range_apply _).2 (old (fld_le c _ ((fld c _).incl_mem X)))
    exact ⟨(e.emb.upow 𝒰).invOn.after (σ.after _ fun _ _ X => c.mono j.le_succ (fld_le c _ ((fld c _).incl_mem X))) r, fun X => SitedFieldEmbedding.apply_invOn _ (r X)⟩
  have up : (SubField.inclusion (fld_mono c lt)).comp (SubField.inclusion (fld_mono c (j + 1).zero_le)) = SubField.inclusion (fld_mono c n.zero_le) :=
    SitedFieldEmbedding.ext fun _ _ _ => (fld c n).incl.eq_iff.1 (by simp)
  refine ⟨stage c (j + 1), toStage c _, ⟨_, fun i => ((toStage c _).change i).cancel ((toStage c n).change i) up⟩, Multi.Hom.ext up, fun i h => high c (mod h),
    fun i h => SitedFieldEmbedding.ext fun _ _ _ => (fld c n).incl.eq_iff.1 (by simp),
    ⟨I, 𝒰, τ.comp (SubField.inclusion (fld_mono c j.zero_le)), ρ, SitedFieldEmbedding.ext fun _ _ _ => ?_, SitedFieldEmbedding.ext fun _ _ _ => ?_, toFirst c j, (copy_comp c (mod j.lt_add_one)).symm⟩,
    fun i h => ⟨τ.comp (copy c (mod h)), e.change.cancel ((toFirst c i).change.trans (((first c).toMap _).change i)) (congrArg τ.comp (copy_comp c (mod h)))⟩,
    fun i h => SitedFieldEmbedding.ext fun _ _ _ => ?_⟩
  all_goals simp [hρ, hτ, Nat.mod_eq_of_lt lt, diag]

end SteinbergRankThree.Descent.Steps.Chain
