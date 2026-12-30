import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.StructureSheafProduct
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.Fractions
import Gln.GaussianModel.Ramanujan.Sheaf.Tensor

noncomputable section

namespace RamanujanBound.Start

open CategoryTheory TensorProduct Variety GrMod LeafTransversalData Filter Topology Module

variable (k : Type) [Field k] [PerfectField k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

def iterateFrobeniusInv (e : ℕ) : k →+* k := (iterateFrobeniusEquiv k p e).symm

theorem iterateFrobeniusInv_pow (e : ℕ) (c : k) : iterateFrobeniusInv k p e (c ^ p ^ e) = c := (iterateFrobeniusEquiv k p e).symm_apply_apply c

theorem tendsto_pow : Tendsto (p ^ ·) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt

theorem tendsto_pow' : Tendsto (p ^ ·) (hyperfilter ℕ) atTop := (tendsto_pow p).mono_left Nat.hyperfilter_le_atTop

variable {k} (X : Variety k) (U : Type) [AddCommGroup U] [Module k U] (δ : X.G) (D : ℕ → LenCat k) (R : ℕ → Type) [∀ e, Ring (R e)]
  [∀ e, Algebra k (R e)]

structure Seed where
  W (e : ℕ) : D e
  ρ (e : ℕ) : R e →+* CategoryTheory.End (W e)
  ρ_algebraMap (e c) : ρ e (algebraMap k _ c) = iterateFrobeniusInv k p e c • 𝟙 (W e)
  op (e : ℕ) : U →ₗ[k] X.A ⊗[k] R e
  op_mem (e u) : op e u ∈ X.constDeg (R e) δ
  size : ℝ
  len_W (e) : len (W e) = size / (p ^ e : ℕ) ^ X.dim

abbrev Part (e : ℕ) (a : X.G) : Type := (whole X).deg (p ^ e • a + 0)

namespace Seed

variable {X p U δ D R} [X.Projective] [X.Integral] (S S' S'' : Seed p X U δ D R) {a b c : X.G}

abbrev level (e : ℕ) : Level (.id X) U δ (p ^ e) (D e) := Start.level (iterateFrobeniusInv k p e) p e (S.ρ e) (S.ρ_algebraMap e) (S.op e) (S.op_mem e)

omit [X.Integral] in
theorem len_level (e g b) : len (((S.level e).sheaf g).obj b) = X.O.h 0 (p ^ e • b + g) / (p ^ e : ℕ) ^ X.dim * S.size :=
  (len_times (k := k) (H := (whole X).deg (p ^ e • b + g))).trans (by rw [S.len_W, finrank_whole]; ring)

omit [X.Projective] [X.Integral] in
theorem size_nonneg : 0 ≤ S.size := by simpa [S.len_W] using len_nonneg (S.W 0)

abbrev levels : Levels (.id X) U δ p fun e => D e where
  level := S.level
  bdd g b := by
    obtain ⟨c, l, h⟩ := (isBigO_sections X.O (r := X.dim) (fun x _ => x.dim_le) b g).exists_nonneg
    refine ⟨c * S.size, ((tendsto_pow' p).eventually h.bound).mono fun e h => (S.len_level e g b).trans_le ?_⟩
    exact mul_le_mul_of_nonneg_right (div_le_of_le_mul₀ (by positivity) l (by simpa using h)) S.size_nonneg
  iso t b u ht gives := by
    obtain ⟨f, l, h⟩ := exists_gap ht b
    refine squeeze_zero (fun _ => isoError_nonneg _) (fun e => ?_) (zero_mul S.size ▸ (l.comp (tendsto_pow' p)).mul_const S.size)
    have m : t.val ∈ X.deg (p ^ e • b + t.deg - (p ^ e • b + 0)) := by simpa using t.mem
    have : Mono (u e) := by
      rw [((gives e).unique fun w => ((free X _ (S.W e)).of_act _ m w).trans
        (matrices_algebraMap _ (S.ρ e) (S.ρ_algebraMap e) ..).symm).trans (free_act (iterateFrobeniusInv k p e) (S.W e) m)]
      exact mono_timesMap _ (injective_whole ht m)
    have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h (p ^ e)) (c := ((p ^ e : ℕ) : ℝ) ^ X.dim) (by positivity)) S.size_nonneg
    rw [isoError_eq, (mono_iff_rank _).1 ‹_›, S.len_level, S.len_level, Function.comp_apply]
    linear_combination this

abbrev coefficients : Coefficients S.levels R where
  π e := matrices X _ (S.ρ e) (S.ρ_algebraMap e)
  op := S.op
  root_eq _ _ := rfl
  op_eq _ _ := rfl
  op_mem := S.op_mem
  mem {e a l v} g b w h := (GrMod.mem_deg (free X _ (S.W e)) _).1 <|
    matrices_mem _ (S.ρ e) (S.ρ_algebraMap e) (a := p ^ e • b + g) (b := p ^ e • (a + b) + (l + g)) h (by module) w

abbrev sheaf : X.Sheaf (Ultra (hyperfilter ℕ) fun e => D e) := S.levels.sheaf 0

def map (l : ∀ e, Part p X e a →ₗ[k] Part p X e b) (f : ∀ e, S.W e ⟶ S'.W e) : S.sheaf.obj a ⟶ S'.sheaf.obj b :=
  S.levels.lim S'.levels fun e => timesMap (iterateFrobeniusInv k p e) (l e) (f e)

variable {S S' S''} (l l' : ∀ e, Part p X e a →ₗ[k] Part p X e b) (f f' : ∀ e, S.W e ⟶ S'.W e)

theorem map_comp (m : ∀ e, Part p X e b →ₗ[k] Part p X e c) (g : ∀ e, S'.W e ⟶ S''.W e) :
    S.map S' l f ≫ S'.map S'' m g = S.map S'' (fun e => m e ∘ₗ l e) fun e => f e ≫ g e :=
  (Levels.lim_comp ..).trans (congrArg (S.levels.lim S''.levels) (funext fun _ => timesMap_comp ..))

theorem map_id : S.map S (a := a) (fun _ => .id) (fun _ => 𝟙 _) = 𝟙 _ :=
  ((NullSerreQuotient.Q _).congr_map (BddFamily.hom_ext fun _ => timesMap_id _)).trans ((NullSerreQuotient.Q _).map_id _)

theorem map_add : S.map S' l (f + f') = S.map S' l f + S.map S' l f' :=
  ((NullSerreQuotient.Q _).congr_map (BddFamily.hom_ext fun e => (timesMap _ (l e)).map_add ..)).trans (NullSerreQuotient.Q _).map_add

theorem add_map : S.map S' (l + l') f = S.map S' l f + S.map S' l' f :=
  ((NullSerreQuotient.Q _).congr_map (BddFamily.hom_ext fun e => LinearMap.map_add₂ (timesMap (iterateFrobeniusInv k p e)) (l e) (l' e) (f e))).trans (NullSerreQuotient.Q _).map_add

theorem map_smul (c : k) : S.map S' l (c • f) = c • S.map S' l f :=
  ((NullSerreQuotient.Q _).congr_map (BddFamily.hom_ext fun e => (timesMap _ (l e)).map_smul ..)).trans ((NullSerreQuotient.Q _).map_smul ..)

theorem tendsto_rank : Tendsto (fun e => RamanujanBound.rank (timesMap (iterateFrobeniusInv k p e) (l e) (f e))) (hyperfilter ℕ) (𝓝 (RamanujanBound.rank (S.map S' l f))) := by
  convert! BddFamily.tendsto_rank (BddFamily.homMk (X := (S.levels.family 0).obj a) (Y := (S'.levels.family 0).obj b)
    fun e => timesMap (iterateFrobeniusInv k p e) (l e) (f e)) using 2
  exact (rank_map (NullSerreQuotient.Q _) _).trans (one_mul _)

theorem act_eq {x : X.A} (h : x ∈ X.deg (b - a)) (H : ∀ e m, (l e m).1 = x ^ p ^ e • m.1) : S.sheaf.act a b x = S.map S l fun _ => 𝟙 _ :=
  congrArg (S.levels.lim S.levels) <| funext fun e =>
    have m : x ^ p ^ e ∈ X.deg (p ^ e • b + 0 - (p ^ e • a + 0)) := by simpa [smul_sub] using X.pow_mem h (p ^ e)
    ((roots_act _ p e _ h).trans (free_act _ _ m)).trans
      (congrArg (timesMap (iterateFrobeniusInv k p e) · (𝟙 (S.W e))) (LinearMap.ext fun m => Subtype.ext (H e m).symm))

theorem act_algebraMap (c : k) : S.sheaf.act a a (algebraMap k X.A c) = c • 𝟙 _ := by
  rw [act_eq (fun e => c ^ p ^ e • .id) (by simpa using SetLike.algebraMap_mem_graded X.deg c) fun e m => by
    rw [← map_pow, algebraMap_smul]; rfl, ← map_id, ← map_smul]
  refine congrArg (S.levels.lim S.levels) (funext fun e => .trans ?_ (LinearMap.map_smul _ c _).symm)
  rw [map_smulₛₗ, iterateFrobeniusInv_pow]; rfl

variable (S S') in
def hom : S.sheaf ⟶ S'.sheaf := S.levels.map S'.levels fun e => (roots X p e 0).mapNat (timesNat _ (f e))

theorem hom_app : (S.hom S' f).app a = S.map S' (fun _ => .id) f := rfl

end Seed

end RamanujanBound.Start
